#!/usr/bin/env python3
"""Solana 1H Bar Paper Sprint (Dec 26) - breadth-gated rotation.

Distinct design for slug u-bryanphan-solana-1h-bar-paper-00ada55c:
cross-sectional momentum is only traded when market breadth confirms.
  * Breadth = fraction of symbols with EMA9>EMA30 and close>EMA30.
    Breadth < 0.30: risk-off - no new buys, tighten trailing stops,
    exit weakest holdings. 0.30-0.50: half size, max 2 names.
    >0.50: full size, max 4 names. Cash is a position.
  * Score = vol-normalised 8h/24h momentum + EMA spread, minus
    distance-from-median penalty (only leaders, not laggards),
    minus RSI>72 exhaustion penalty. Ranked cross-sectionally.
  * Drawdown guard tiers vs peak equity: -6% -> 0.6x size,
    -10% -> 0.35x, -14% -> no new buys until recovery to -8%.
  * Exits: vol-scaled hard stop, trailing give-back, trend break,
    breadth-collapse exit for weakest, stale timeout, rotation
    when outsider beats weakest holding by hysteresis margin.
  * Activity guard for 72h window: late probe/rotation if fills lag,
    but never probe when breadth is risk-off.
Long only, deterministic, stdlib only. NDJSON bars-replay/v1:
hello/done no reply, batch -> {"type":"reply","seq":..,"orders":[..]}.
Warmup recorded not traded. Account/fills authoritative for qty.
"""
import json, math, sys
EMA_F, EMA_S, RSI_P = 9, 30, 14
MIN_BARS, MAX_NAMES = 32, 4
BASE_FRAC, MIN_FRAC, MAX_FRAC = 0.19, 0.06, 0.22
REF_VOL, DEPTH_FRAC = 0.011, 0.01
BUY_BPS, SELL_BPS = 110, 140
ROT_MARGIN, MAX_HOLD, COOLDOWN = 0.9, 55, 6
FALLBACK = 10_000_000_000

def inum(v, d=0):
    if isinstance(v, bool) or v is None: return d
    try: return int(v)
    except (TypeError, ValueError):
        try: return int(float(v))
        except (TypeError, ValueError): return d
def fnum(v, d=0.0):
    if isinstance(v, bool) or v is None: return d
    try: return float(v)
    except (TypeError, ValueError): return d

class Sym:
    __slots__=("closes","highs","depth","qty","entry","peak","entry_bar","bars","pending","pending_since","cool_until")
    def __init__(self):
        self.closes=[];self.highs=[];self.depth=0;self.qty=0;self.entry=0.0
        self.peak=0.0;self.entry_bar=-1;self.bars=0;self.pending=None
        self.pending_since=-1;self.cool_until=-1
    def add(self,bar):
        c=fnum(bar.get("c",bar.get("close")))
        if c<=0: return False
        h=fnum(bar.get("h",bar.get("high")),c)
        self.closes.append(c);self.highs.append(h if h>0 else c)
        dep=bar.get("c_depth") or bar.get("o_depth") or []
        if isinstance(dep,list) and dep:
            vals=[inum(x) for x in dep if inum(x)>0]
            if vals: self.depth=min(vals)
        self.bars+=1
        if self.qty>0: self.peak=max(self.peak,self.highs[-1])
        if len(self.closes)>500: del self.closes[:150];del self.highs[:150]
        return True
    def ema(self,span):
        n=len(self.closes)
        if n<span: return 0.0
        v=sum(self.closes[:span])/span;k=2.0/(span+1)
        for c in self.closes[span:]: v+=k*(c-v)
        return v
    def rsi(self):
        n=len(self.closes)
        if n<=RSI_P: return 50.0
        g=l=0.0
        for i in range(n-RSI_P,n):
            d=self.closes[i]-self.closes[i-1]
            if d>0: g+=d
            else: l-=d
        if l<=0: return 100.0 if g>0 else 50.0
        return 100.0-100.0/(1.0+g/l)
    def vol(self):
        n=len(self.closes);w=min(24,n-1)
        if w<4: return REF_VOL
        rets=[math.log(self.closes[i]/self.closes[i-1]) for i in range(n-w,n) if self.closes[i-1]>0]
        if len(rets)<4: return REF_VOL
        m=sum(rets)/len(rets);var=sum((r-m)**2 for r in rets)/len(rets)
        return min(max(math.sqrt(var),0.0015),0.08)
    def mom(self,b):
        if len(self.closes)<=b or self.closes[-b-1]<=0: return 0.0
        return self.closes[-1]/self.closes[-b-1]-1.0
    def trend_up(self):
        f,s=self.ema(EMA_F),self.ema(EMA_S)
        return f>s>0 and self.closes[-1]>s
    def raw_score(self):
        v=self.vol();f,s=self.ema(EMA_F),self.ema(EMA_S)
        if f<=0 or s<=0: return -99.0
        spread=(f-s)/self.closes[-1]
        val=(self.mom(24)/(v*math.sqrt(24))+0.8*self.mom(8)/(v*math.sqrt(8))
             +1.2*spread/(v*3.0))
        r=self.rsi()
        if r>72: val-=(r-72)/16.0
        elif r<40: val-=(40-r)/28.0
        return val

class Strategy:
    def __init__(self):
        self.syms={};self.scales={};self.cash=0;self.equity=0;self.warmup=0
        self.max_w=2500;self.max_orders=16;self.max_open=10
        self.min_notional=1_000_000;self.qscale=6;self.tradable=0
        self.fills=0;self.counter=0;self.batches=0;self.peak_eq=0;self.dd_lock=False
    def st(self,s):
        if s not in self.syms: self.syms[s]=Sym()
        return self.syms[s]
    def hello(self,m):
        self.warmup=inum(m.get("warmup_bars"))
        for i in m.get("symbols") or []:
            if isinstance(i,dict) and i.get("symbol"):
                s=str(i["symbol"]);self.scales[s]=(inum(i.get("price_scale"),6),inum(i.get("qty_scale"),6));self.st(s)
        cap=m.get("capital") or {};self.qscale=inum(cap.get("quote_scale"),6)
        u=inum(cap.get("quote_units"))
        if u>0: self.cash=self.equity=u
        caps=m.get("caps") or {};self.max_w=inum(caps.get("max_weight_bps"),2500)
        self.max_orders=max(1,inum(caps.get("max_orders_per_bar"),16))
        self.max_open=max(1,inum(caps.get("max_open_positions"),10))
        self.min_notional=inum((m.get("fees") or {}).get("min_notional_quote_units"),1_000_000)
    def account(self,a):
        if not isinstance(a,dict): return
        c=inum(a.get("cash_quote_units"),-1)
        if c>=0: self.cash=c
        e=inum(a.get("equity_quote_units"),-1)
        if e>0: self.equity=e
        pos=a.get("positions")
        if isinstance(pos,list):
            seen=set()
            for p in pos:
                if not isinstance(p,dict) or not p.get("symbol"): continue
                s=str(p["symbol"]);seen.add(s);st=self.st(s);q=inum(p.get("qty"));cost=inum(p.get("cost_quote_units"))
                if q>0:
                    if st.qty<=0 and st.entry_bar<0: st.entry_bar=st.bars
                    st.qty=q;ps,qs=self.scales.get(s,(6,6))
                    if cost>0: st.entry=cost*(10.0**(ps+qs-self.qscale))/q
                    if st.peak<=0 and st.closes: st.peak=max(st.closes[-1],st.entry)
                else: st.qty=0
            for s,st in self.syms.items():
                if s not in seen and st.pending!="buy" and st.qty>0:
                    st.qty=0;st.entry=0.0;st.peak=0.0;st.entry_bar=-1
    def apply_fills(self,fills):
        if not isinstance(fills,list): return
        for f in fills:
            if not isinstance(f,dict) or not f.get("symbol"): continue
            st=self.st(str(f["symbol"]));st.pending=None
            if f.get("status")!="filled": continue
            self.fills+=1;q=inum(f.get("qty"));px=fnum(f.get("price"));side=str(f.get("side","")).lower()
            if side=="buy" and q>0:
                st.entry=((st.entry*st.qty+px*q)/(st.qty+q)) if st.qty>0 and st.entry>0 and px>0 else (px or st.entry)
                st.qty+=q
                if st.entry_bar<0: st.entry_bar=st.bars
                st.peak=max(st.peak,px)
            elif side=="sell" and q>0:
                st.qty=max(0,st.qty-q)
                if st.qty==0: st.entry=0.0;st.peak=0.0;st.entry_bar=-1
    def cid(self,seq,sym,side):
        self.counter+=1;clean="".join(c for c in sym if c.isalnum()) or "SYM"
        return "z2-%s-%s-%s-%d"%(seq,clean,side,self.counter)
    def eq(self): return self.equity or self.cash or FALLBACK
    def buy(self,seq,sym,st,cash_left,scale):
        frac=max(MIN_FRAC,min(MAX_FRAC,BASE_FRAC*REF_VOL/st.vol()))*scale
        frac=min(frac,(self.max_w-200)/10000.0)
        notional=min(int(self.eq()*frac),int(cash_left*0.97))
        if st.depth>0: notional=min(notional,int(st.depth*DEPTH_FRAC))
        if notional<max(self.min_notional,1): return None
        return ({"side":"buy","client_id":self.cid(seq,sym,"buy"),"symbol":sym,
                 "notional_quote_units":str(notional),"max_slippage_bps":BUY_BPS},notional)
    def sell(self,seq,sym,st):
        if st.qty<=0: return None
        return {"side":"sell","client_id":self.cid(seq,sym,"sell"),"symbol":sym,
                "qty":str(int(st.qty)),"max_slippage_bps":SELL_BPS}
    def exit_reason(self,st,breadth):
        close,entry,vol=st.closes[-1],st.entry,st.vol()
        if entry>0:
            gain=close/entry-1.0
            if gain<=-min(0.085,max(0.038,3.2*vol)): return "hard_stop"
            if gain>=0.16 and st.rsi()>=77: return "exhaustion"
            if st.peak>entry*1.035:
                gb=min(0.075,max(0.03,2.5*vol))*(0.7 if breadth<0.30 else 1.0)
                if close<=st.peak*(1-gb): return "trailing"
            if st.entry_bar>=0 and st.bars-st.entry_bar>=MAX_HOLD and gain<0.01: return "stale"
        if not st.trend_up() and st.rsi()<44: return "trend_break"
        return None
    def decide(self,seq,touched):
        equity=self.eq();self.peak_eq=max(self.peak_eq,equity)
        dd=1-equity/self.peak_eq if self.peak_eq>0 else 0.0
        if dd>=0.14: self.dd_lock=True
        if self.dd_lock and dd<=0.08: self.dd_lock=False
        dd_scale=0.0 if self.dd_lock else (0.35 if dd>=0.10 else 0.6 if dd>=0.06 else 1.0)
        orders=[]
        for st in self.syms.values():
            if st.pending and self.batches-st.pending_since>4: st.pending=None
        eligible=[s for s in touched if len(self.syms[s].closes)>=MIN_BARS]
        breadth=(sum(1 for s in eligible if self.syms[s].trend_up())/len(eligible)) if eligible else 0.0
        raw={s:self.syms[s].raw_score() for s in eligible}
        vals=sorted(raw.values());median=vals[len(vals)//2] if vals else 0.0
        score={s:raw[s]-0.35*max(0.0,median-raw[s]) for s in eligible}
        ranked=sorted(eligible,key=lambda s:(-score[s],s))
        outsider=next(((score[s],s) for s in ranked if self.syms[s].qty<=0 and not self.syms[s].pending),None)
        sold=set()
        def do_sell(sym):
            st=self.syms[sym];o=self.sell(seq,sym,st)
            if o: orders.append(o);sold.add(sym);st.pending="sell";st.pending_since=self.batches;st.cool_until=st.bars+COOLDOWN
        for sym in touched:
            st=self.syms[sym]
            if st.qty>0 and not st.pending and self.exit_reason(st,breadth): do_sell(sym)
        held=[s for s in touched if self.syms[s].qty>0 and not self.syms[s].pending and s in score]
        # Breadth collapse: shed weakest holding into cash
        if breadth<0.30 and held and self.tradable%3==0:
            weakest=min(held,key=lambda s:(score[s],s))
            if score[weakest]<0: do_sell(weakest);held.remove(weakest)
        force=self.tradable>=44 and self.fills+len(orders)<9 and self.tradable%6==0
        if (self.tradable%4==0 or force) and held and outsider and breadth>=0.30:
            weakest=min(held,key=lambda s:(score[s],s));gap=outsider[0]-score[weakest]
            if gap>=ROT_MARGIN or (force and gap>0.15): do_sell(weakest)
        if breadth<0.30 or dd_scale==0.0:
            return orders[:self.max_orders]  # cash when breadth weak / DD lock
        max_names=2 if breadth<0.50 else MAX_NAMES
        breadth_scale=0.55 if breadth<0.50 else 1.0
        open_count=sum(1 for s,st in self.syms.items() if s not in sold and (st.qty>0 or st.pending=="buy"))
        slots=min(max_names,self.max_open)-open_count
        cash_left=self.cash or equity
        probe=open_count<2 and self.tradable>=12
        for sym in ranked:
            if slots<=0 or len(orders)>=self.max_orders: break
            st=self.syms[sym]
            if st.qty>0 or st.pending or sym in sold or st.bars<=st.cool_until: continue
            rsi=st.rsi();gated=score[sym]>0.3 and st.trend_up() and 47<=rsi<=72 and score[sym]>=median
            scale=breadth_scale*dd_scale
            if not gated:
                if not (probe and score[sym]>-0.15 and rsi>=44 and st.ema(EMA_F)>st.ema(EMA_S)*0.995): continue
                scale*=0.5
            if open_count>=3 and score[sym]<1.0: continue
            # Late window: a fresh buy needs exceptional strength to
            # overcome fees/slippage before the 72h window closes.
            if self.tradable>=66 and score[sym]<1.2: continue
            if self.tradable>=70: continue
            made=self.buy(seq,sym,st,cash_left,scale)
            if not made: continue
            o,notional=made;orders.append(o);cash_left-=notional
            st.pending="buy";st.pending_since=self.batches;slots-=1;open_count+=1
        return orders[:self.max_orders]
    def batch(self,m):
        self.batches+=1;seq=inum(m.get("seq"),self.batches);touched=[]
        for bar in m.get("bars") or []:
            if isinstance(bar,dict) and bar.get("symbol"):
                s=str(bar["symbol"])
                if self.st(s).add(bar) and s not in touched: touched.append(s)
        self.apply_fills(m.get("fills"));self.account(m.get("account"))
        if seq<self.warmup: return {"type":"reply","seq":seq,"orders":[]}
        self.tradable+=1
        return {"type":"reply","seq":seq,"orders":self.decide(seq,touched)}

def main():
    strat=Strategy()
    for line in sys.stdin:
        line=line.strip()
        if not line: continue
        try: m=json.loads(line)
        except ValueError: continue
        if not isinstance(m,dict): continue
        kind=str(m.get("type") or "").lower()
        if kind=="hello": strat.hello(m)
        elif kind=="done": break
        elif kind=="batch":
            sys.stdout.write(json.dumps(strat.batch(m),separators=(",",":"))+"\n");sys.stdout.flush()
if __name__=="__main__": main()
