"""Deterministic OTC-only signal engine. Uses closed, observed candles only."""
from __future__ import annotations
import json, math, sqlite3, time, os, threading
from functools import wraps
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterable, Sequence

@dataclass(frozen=True)
class Candle:
    ts: int; open: float; high: float; low: float; close: float; volume: float

@dataclass
class EngineConfig:
    min_payout_pct: float = 80.0
    min_confidence: float = 0.68
    max_tick_age_sec: float = 95.0
    max_gap_atr: float = 5.0
    frozen_candles: int = 5
    loss_zone_atr: float = 0.65
    loss_zone_block_score: float = 0.78
    loss_zone_half_life_hours: float = 72.0
    daily_loss_limit: float = 3.0
    cooldown_losses: int = 2
    cooldown_minutes: int = 15
    expiry_candles: int = 2
    min_1m_candles: int = 80
    min_5m_candles: int = 60


def _finite(x): return isinstance(x, (int,float)) and math.isfinite(float(x))
def _clamp(x, lo=0.0, hi=1.0): return max(lo, min(hi, float(x)))
def _ema(v: Sequence[float], n: int):
    if len(v) < n: return []
    out=[sum(v[:n])/n]; a=2/(n+1)
    for x in v[n:]: out.append(a*x+(1-a)*out[-1])
    return [float('nan')]*(n-1)+out

def _atr(cs: Sequence[Candle], n=14):
    if len(cs)<n+1: return None
    tr=[]
    for i in range(len(cs)-n,len(cs)):
        c,p=cs[i],cs[i-1]
        tr.append(max(c.high-c.low,abs(c.high-p.close),abs(c.low-p.close)))
    return sum(tr)/len(tr)

def _rsi(closes, n=14):
    if len(closes)<n+2: return None
    d=[closes[i]-closes[i-1] for i in range(1,len(closes))][-n:]
    g=sum(max(x,0) for x in d)/n; l=sum(max(-x,0) for x in d)/n
    if l==0: return 100.0
    return 100-100/(1+g/l)

def _macd(closes):
    f,s=_ema(closes,12),_ema(closes,26)
    if not f or not s: return None
    line=[a-b for a,b in zip(f,s) if math.isfinite(a) and math.isfinite(b)]
    sig=_ema(line,9)
    return None if not sig or not math.isfinite(sig[-1]) else (line[-1],sig[-1])

def _stoch(cs, n=14):
    if len(cs)<n: return None
    w=cs[-n:]; lo=min(x.low for x in w); hi=max(x.high for x in w)
    return 50.0 if hi==lo else (cs[-1].close-lo)/(hi-lo)*100

def _bollinger(closes,n=20):
    if len(closes)<n:return None
    w=closes[-n:]; m=sum(w)/n; sd=(sum((x-m)**2 for x in w)/n)**.5
    return (m+2*sd,m,m-2*sd)

def _patterns(cs: Sequence[Candle], atr: float):
    if len(cs)<3:return []
    c,p=cs[-1],cs[-2]; rng=max(c.high-c.low,1e-12); body=abs(c.close-c.open)
    upper=c.high-max(c.open,c.close); lower=min(c.open,c.close)-c.low
    rel=max(atr,1e-12); out=[]
    def add(name,side,raw):
        # Quality combines shape ratios and scale relative to ATR; bounded [0,1].
        scale=_clamp(rng/(1.8*rel)); out.append({'name':name,'side':side,'quality':round(_clamp(raw)*(.65+.35*scale),4)})
    if body/rng<=.10: add('Doji','NONE',.65)
    if body>1e-12 and lower>=2*body and upper<=.5*body and c.close>c.open: add('Hammer','CALL',_clamp(lower/(3*body)))
    if body>1e-12 and upper>=2*body and lower<=.5*body and c.close<c.open: add('Shooting Star','PUT',_clamp(upper/(3*body)))
    if lower>=2*max(body,rel*.015) and lower>upper*1.5: add('Bullish Pin Bar','CALL',_clamp(lower/(3*max(body,rel*.015))))
    if upper>=2*max(body,rel*.015) and upper>lower*1.5: add('Bearish Pin Bar','PUT',_clamp(upper/(3*max(body,rel*.015))))
    if p.close<p.open and c.close>c.open and c.open<=p.close and c.close>=p.open: add('Bullish Engulfing','CALL',.9)
    if p.close>p.open and c.close<c.open and c.open>=p.close and c.close<=p.open: add('Bearish Engulfing','PUT',.9)
    if c.high<p.high and c.low>p.low: add('Inside Bar','CALL' if c.close>=c.open else 'PUT',.55)
    return out

def resample_5m(rows: Sequence[Candle]):
    groups={}
    for c in rows:
        b=c.ts//300*300
        if b not in groups: groups[b]=[b,c.open,c.high,c.low,c.close,c.volume,1,[c.ts]]
        else:
            g=groups[b];g[2]=max(g[2],c.high);g[3]=min(g[3],c.low);g[4]=c.close;g[5]+=c.volume;g[6]+=1;g[7].append(c.ts)
    # Only full, five-observed-minute bars. Partial bars are never used.
    return [Candle(int(g[0]),g[1],g[2],g[3],g[4],g[5]) for g in (groups[k] for k in sorted(groups)) if g[6]==5 and sorted(g[7])==[g[0]+j*60 for j in range(5)]]

def _db_locked(method):
    @wraps(method)
    def wrapper(self, *args, **kwargs):
        with self._lock:
            return method(self, *args, **kwargs)
    return wrapper

class LossZoneDB:
    def __init__(self,path='otc_engine.sqlite3'):
        self.path=str(path); Path(self.path).parent.mkdir(parents=True,exist_ok=True)
        self._lock=threading.RLock()
        self.conn=sqlite3.connect(self.path,timeout=30,check_same_thread=False)
        self.conn.execute('PRAGMA journal_mode=WAL')
        self.conn.executescript('''
        CREATE TABLE IF NOT EXISTS loss_zones(
          id INTEGER PRIMARY KEY, asset TEXT NOT NULL,timeframe TEXT NOT NULL,entry_price REAL NOT NULL,
          zone_low REAL NOT NULL,zone_high REAL NOT NULL,direction TEXT NOT NULL,pattern TEXT,payout REAL,
          volatility_regime TEXT,minute_bucket INTEGER,loss_reason TEXT,created_at REAL NOT NULL);
        CREATE INDEX IF NOT EXISTS ix_loss_asset_time ON loss_zones(asset,created_at);
        CREATE TABLE IF NOT EXISTS trade_journal(
          id INTEGER PRIMARY KEY,asset TEXT,signal TEXT,entry_price REAL,payout REAL,expiry_candles INTEGER,
          confidence REAL,regime TEXT,pattern TEXT,features_json TEXT,opened_at REAL,closed_at REAL,
          result TEXT,pnl REAL,loss_reason TEXT);
        CREATE TABLE IF NOT EXISTS calibration(
          regime TEXT,feature TEXT,weight REAL NOT NULL,updated_at REAL NOT NULL,PRIMARY KEY(regime,feature));
        CREATE TABLE IF NOT EXISTS risk_state(day TEXT PRIMARY KEY,loss_total REAL NOT NULL,loss_streak INTEGER NOT NULL,cooldown_until REAL NOT NULL);
        CREATE TABLE IF NOT EXISTS shadow_comparison(ts REAL,asset TEXT,new_signal TEXT,legacy_signal TEXT,PRIMARY KEY(ts,asset));
        CREATE TABLE IF NOT EXISTS legacy_imports(source_db TEXT NOT NULL,legacy_id TEXT NOT NULL,imported_at REAL NOT NULL,PRIMARY KEY(source_db,legacy_id));
        CREATE TABLE IF NOT EXISTS signal_observations(
          id INTEGER PRIMARY KEY, asset TEXT NOT NULL, signal TEXT NOT NULL, entry_price REAL NOT NULL,
          expiry_candles INTEGER NOT NULL, confidence REAL NOT NULL, regime TEXT, pattern TEXT,
          features_json TEXT, atr REAL, payout REAL, signal_ts INTEGER NOT NULL, target_ts INTEGER NOT NULL,
          actual_close REAL, actual_side TEXT, result TEXT, created_at REAL NOT NULL, settled_at REAL,
          UNIQUE(asset,signal_ts));
        CREATE INDEX IF NOT EXISTS ix_signal_obs_pending ON signal_observations(asset,result,target_ts);
        CREATE INDEX IF NOT EXISTS ix_signal_obs_created ON signal_observations(created_at);
        '''); self.conn.commit()
    @_db_locked
    def zone_score(self,asset,price,atr,now=None,half_life_hours=72,margin_atr=0.65):
        now=now or time.time(); rows=self.conn.execute('SELECT zone_low,zone_high,created_at FROM loss_zones WHERE asset=?',(asset,)).fetchall()
        score=0.0; hits=0
        for lo,hi,ts in rows:
            margin=max(atr*margin_atr,1e-12)
            dist=0 if lo<=price<=hi else min(abs(price-lo),abs(price-hi))
            if dist>margin:continue
            decay=2**(-max(0,now-ts)/(half_life_hours*3600))
            proximity=1-dist/margin
            score+=decay*proximity;hits+=1
        # Repeated losses in nearby zones increase risk non-linearly.
        return _clamp(1-math.exp(-score*(1+max(0,hits-1)*.35))),hits
    @_db_locked
    def record_loss(self,asset,timeframe,entry,atr,direction,pattern,payout,regime,minute_bucket,reason,created_at=None):
        created_at=created_at or time.time(); half=max(atr*.45,1e-12)
        self.conn.execute('INSERT INTO loss_zones(asset,timeframe,entry_price,zone_low,zone_high,direction,pattern,payout,volatility_regime,minute_bucket,loss_reason,created_at) VALUES(?,?,?,?,?,?,?,?,?,?,?,?)',
          (asset,timeframe,entry,entry-half,entry+half,direction,pattern,payout,regime,minute_bucket,reason,created_at));self.conn.commit()
    @_db_locked
    def journal_open(self,**d):
        cur=self.conn.execute('INSERT INTO trade_journal(asset,signal,entry_price,payout,expiry_candles,confidence,regime,pattern,features_json,opened_at) VALUES(?,?,?,?,?,?,?,?,?,?)',
          (d['asset'],d['signal'],d['entry_price'],d['payout'],d['expiry_candles'],d['confidence'],d['regime'],d.get('pattern'),json.dumps(d.get('features',{}),separators=(',',':')),d.get('opened_at',time.time())))
        self.conn.commit();return cur.lastrowid
    def journal_summary(self, days=1):
        """Read journal statistics through a thread-local SQLite connection.

        The engine's write connection (self.conn) may belong to the WebSocket
        worker thread.  PnL can be requested by the Telegram/UI thread, so this
        method must not reuse self.conn across threads.
        """
        cutoff = time.time() - max(1, int(days)) * 86400
        read_conn = sqlite3.connect(self.path, timeout=30)
        try:
            read_conn.execute('PRAGMA busy_timeout=30000')
            read_conn.execute('PRAGMA query_only=ON')
            row = read_conn.execute("""SELECT
                COUNT(CASE WHEN result IN ('WIN','LOSS','TIE') THEN 1 END),
                SUM(CASE WHEN result='WIN' THEN 1 ELSE 0 END),
                SUM(CASE WHEN result='LOSS' THEN 1 ELSE 0 END),
                SUM(CASE WHEN result='TIE' THEN 1 ELSE 0 END),
                COALESCE(SUM(CASE WHEN result IN ('WIN','LOSS','TIE') THEN pnl ELSE 0 END),0),
                COALESCE(MAX(CASE WHEN result='WIN' THEN pnl END),0),
                COALESCE(MIN(CASE WHEN result='LOSS' THEN pnl END),0),
                COALESCE(SUM(CASE WHEN result='WIN' AND pnl>0 THEN pnl ELSE 0 END),0),
                COALESCE(SUM(CASE WHEN result='LOSS' AND pnl<0 THEN ABS(pnl) ELSE 0 END),0),
                SUM(CASE WHEN result IS NULL THEN 1 ELSE 0 END)
                FROM trade_journal WHERE opened_at>=?""", (cutoff,)).fetchone()
        finally:
            read_conn.close()

        total, wins, losses, ties, pnl, max_win, max_loss, gp, gl, pending = row
        decided = int(wins or 0) + int(losses or 0)
        return {
            'samples': int(total or 0), 'wins': int(wins or 0), 'losses': int(losses or 0),
            'ties': int(ties or 0), 'pending': int(pending or 0), 'total_pnl': float(pnl or 0),
            'max_win': float(max_win or 0), 'max_loss': float(max_loss or 0),
            'win_rate': (int(wins or 0) / decided * 100.0) if decided else 0.0,
            'profit_factor': (float(gp or 0) / float(gl or 0)) if gl else (float('inf') if gp else 0.0),
        }

    @_db_locked
    def journal_close(self,journal_id,result,pnl,reason=None,closed_at=None):
        row=self.conn.execute('SELECT asset,signal,entry_price,payout,confidence,regime,pattern,features_json,opened_at FROM trade_journal WHERE id=?',(journal_id,)).fetchone()
        if not row:return
        self.conn.execute('UPDATE trade_journal SET result=?,pnl=?,loss_reason=?,closed_at=? WHERE id=?',(result,pnl,reason,closed_at or time.time(),journal_id));self.conn.commit()
        if result=='LOSS':
            asset,side,entry,payout,conf,regime,pattern,features,opened=row
            f=json.loads(features or '{}');atr=float(f.get('atr') or 0)
            self.record_loss(asset,'1m',entry,atr,side,pattern,payout,regime,int(opened//60),reason)
            self.update_calibration(regime,f,result)
        elif result=='WIN':
            f=json.loads(row[7] or '{}');self.update_calibration(row[5],f,result)
    @_db_locked
    def update_calibration(self,regime,features,result):
        # Small bounded online update; only observed settled journal rows update weights.
        delta=.015 if result=='WIN' else -.015
        for name,value in features.items():
            if not isinstance(value,(int,float)) or not math.isfinite(value):continue
            old=self.conn.execute('SELECT weight FROM calibration WHERE regime=? AND feature=?',(regime,name)).fetchone()
            weight=1.0 if not old else float(old[0]); weight=max(.65,min(1.35,weight+delta*(1 if value>=0 else -1)))
            self.conn.execute('INSERT INTO calibration(regime,feature,weight,updated_at) VALUES(?,?,?,?) ON CONFLICT(regime,feature) DO UPDATE SET weight=excluded.weight,updated_at=excluded.updated_at',(regime,name,weight,time.time()))
        self.conn.commit()
    def record_signal_observation(self, asset, signal, entry_price, expiry_candles, confidence,
                                  regime=None, pattern=None, features=None, atr=None, payout=None,
                                  signal_ts=None):
        """Persist a non-executed OTC signal for shadow evaluation; never places an order."""
        signal=str(signal or '').upper()
        if signal not in ('CALL','PUT'):
            return False
        try:
            entry=float(entry_price); expiry=int(expiry_candles); ts=int(signal_ts)
        except (TypeError,ValueError):
            return False
        if not math.isfinite(entry) or entry<=0 or expiry not in (2,3) or ts<=0:
            return False
        conn=sqlite3.connect(self.path,timeout=30)
        try:
            conn.execute('PRAGMA busy_timeout=30000')
            cur=conn.execute('''INSERT OR IGNORE INTO signal_observations
                (asset,signal,entry_price,expiry_candles,confidence,regime,pattern,features_json,atr,payout,signal_ts,target_ts,created_at)
                VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)''',
                (str(asset),signal,entry,expiry,float(confidence or 0),str(regime or 'UNKNOWN'),pattern,
                 json.dumps(features or {},separators=(',',':')),float(atr or 0),float(payout or 0),ts,
                 ts+expiry*60,time.time()))
            conn.commit()
            return cur.rowcount==1
        finally:
            conn.close()

    def settle_signal_observations(self, asset, candle_ts, close_price):
        """Settle shadow signals only against the exact observed expiry candle close."""
        try:
            candle_ts=int(candle_ts); close_price=float(close_price)
        except (TypeError,ValueError):
            return {'settled':0,'skipped':0}
        if not math.isfinite(close_price) or close_price<=0:
            return {'settled':0,'skipped':0}
        conn=sqlite3.connect(self.path,timeout=30)
        settled=skipped=0
        try:
            conn.execute('PRAGMA busy_timeout=30000')
            conn.execute('BEGIN IMMEDIATE')
            # If the exact expiry candle was missed, mark the observation as unavailable;
            # never substitute a later candle and distort the measured result.
            stale=conn.execute('''SELECT id FROM signal_observations
                WHERE asset=? AND result IS NULL AND target_ts<?''',(str(asset),candle_ts)).fetchall()
            for (oid,) in stale:
                conn.execute("UPDATE signal_observations SET result='NO_DATA',settled_at=? WHERE id=?",(time.time(),oid))
                skipped+=1
            rows=conn.execute('''SELECT id,signal,entry_price,regime,features_json FROM signal_observations
                WHERE asset=? AND result IS NULL AND target_ts=?''',(str(asset),candle_ts)).fetchall()
            for oid,signal,entry,regime,features_json in rows:
                actual='CALL' if close_price>float(entry) else ('PUT' if close_price<float(entry) else 'TIE')
                result='TIE' if actual=='TIE' else ('WIN' if actual==signal else 'LOSS')
                conn.execute('''UPDATE signal_observations SET actual_close=?,actual_side=?,result=?,settled_at=? WHERE id=?''',
                             (close_price,actual,result,time.time(),oid))
                if result in ('WIN','LOSS'):
                    try: features=json.loads(features_json or '{}')
                    except Exception: features={}
                    delta=.015 if result=='WIN' else -.015
                    for name,value in features.items():
                        if not isinstance(value,(int,float)) or not math.isfinite(value):
                            continue
                        old=conn.execute('SELECT weight FROM calibration WHERE regime=? AND feature=?',(regime,name)).fetchone()
                        weight=1.0 if not old else float(old[0])
                        weight=max(.65,min(1.35,weight+delta*(1 if value>=0 else -1)))
                        conn.execute('''INSERT INTO calibration(regime,feature,weight,updated_at) VALUES(?,?,?,?)
                            ON CONFLICT(regime,feature) DO UPDATE SET weight=excluded.weight,updated_at=excluded.updated_at''',
                            (regime,name,weight,time.time()))
                settled+=1
            conn.commit()
            return {'settled':settled,'skipped':skipped}
        except Exception:
            conn.rollback()
            raise
        finally:
            conn.close()

    def signal_observation_summary(self, days=30):
        cutoff=time.time()-max(1,int(days))*86400
        conn=sqlite3.connect(self.path,timeout=30)
        try:
            conn.execute('PRAGMA busy_timeout=30000')
            row=conn.execute('''SELECT COUNT(*),
                SUM(CASE WHEN result='WIN' THEN 1 ELSE 0 END),
                SUM(CASE WHEN result='LOSS' THEN 1 ELSE 0 END),
                SUM(CASE WHEN result='TIE' THEN 1 ELSE 0 END),
                SUM(CASE WHEN result IS NULL THEN 1 ELSE 0 END),
                SUM(CASE WHEN result='NO_DATA' THEN 1 ELSE 0 END)
                FROM signal_observations WHERE created_at>=?''',(cutoff,)).fetchone()
            total,wins,losses,ties,pending,no_data=[int(x or 0) for x in row]
            decided=wins+losses
            return {'samples':total,'wins':wins,'losses':losses,'ties':ties,'pending':pending,
                    'no_data':no_data,'decided':decided,'accuracy':wins/decided*100.0 if decided else None}
        finally:
            conn.close()

    def record_shadow(self,ts,asset,new_signal,legacy_signal):
        conn=sqlite3.connect(self.path,timeout=30)
        try:
            conn.execute('PRAGMA busy_timeout=30000')
            conn.execute('INSERT OR REPLACE INTO shadow_comparison(ts,asset,new_signal,legacy_signal) VALUES(?,?,?,?)',
                         (float(ts),str(asset),str(new_signal),str(legacy_signal)))
            conn.commit()
        finally:
            conn.close()
    @_db_locked
    def feature_weight(self,regime,feature):
        row=self.conn.execute('SELECT weight FROM calibration WHERE regime=? AND feature=?',(regime,feature)).fetchone()
        return 1.0 if not row else max(.65,min(1.35,float(row[0])))
    @_db_locked
    def risk_status(self,loss_limit,cooldown_losses,cooldown_minutes,now=None):
        now=now or time.time(); day=datetime.fromtimestamp(now,timezone.utc).strftime('%Y-%m-%d')
        row=self.conn.execute('SELECT loss_total,loss_streak,cooldown_until FROM risk_state WHERE day=?',(day,)).fetchone()
        return {'day':day,'loss_total':0.0,'loss_streak':0,'cooldown_until':0.0} if not row else {'day':day,'loss_total':row[0],'loss_streak':row[1],'cooldown_until':row[2]}
    @_db_locked
    def record_risk_result(self,pnl,cooldown_losses,cooldown_minutes,now=None):
        now=now or time.time();day=datetime.fromtimestamp(now,timezone.utc).strftime('%Y-%m-%d');s=self.risk_status(0,0,0,now)
        loss_total=s['loss_total']+max(0,-pnl);streak=s['loss_streak']+1 if pnl<0 else 0
        until=now+cooldown_minutes*60 if streak>=cooldown_losses else (0 if pnl>0 else s['cooldown_until'])
        self.conn.execute('INSERT INTO risk_state(day,loss_total,loss_streak,cooldown_until) VALUES(?,?,?,?) ON CONFLICT(day) DO UPDATE SET loss_total=excluded.loss_total,loss_streak=excluded.loss_streak,cooldown_until=excluded.cooldown_until',(day,loss_total,streak,until));self.conn.commit()
        return {'day':day,'loss_total':loss_total,'loss_streak':streak,'cooldown_until':until}

class OTCSignalEngine:
    def __init__(self,db:LossZoneDB,config:EngineConfig|None=None,use_loss_memory=True):
        self.db=db;self.cfg=config or EngineConfig();self.use_loss_memory=use_loss_memory
        self.ml_model=None;self.ml_features=[]
        model_path=os.getenv('OTC_LGBM_MODEL','').strip()
        if model_path and os.path.isfile(model_path):
            try:
                import lightgbm as lgb
                self.ml_model=lgb.Booster(model_file=model_path)
                self.ml_features=list(self.ml_model.feature_name())
            except Exception as exc:
                print(f'[OTC-ML-DISABLED] {type(exc).__name__}: {exc}')
    def evaluate(self,asset:str,rows_1m:Iterable, payout_pct:float|None, now:float|None=None):
        now=now or time.time(); cs=[]
        for r in rows_1m:
            try:
                c=Candle(int(r[0]),float(r[1]),float(r[2]),float(r[3]),float(r[4]),float(r[5] if len(r)>5 else 0))
                if not all(_finite(x) for x in (c.open,c.high,c.low,c.close,c.volume)) or c.low<=0 or c.high<c.low or not(c.low<=c.open<=c.high and c.low<=c.close<=c.high):continue
                cs.append(c)
            except (ValueError,TypeError,IndexError):continue
        cs=sorted({c.ts:c for c in cs}.values(),key=lambda x:x.ts)
        # The timestamp is the candle open; exclude any candle that has not fully closed yet.
        cs=[c for c in cs if c.ts+60<=now]
        def no(reason,**extra):return {'asset':asset,'signal':'NO_TRADE','expiry_candles':self.cfg.expiry_candles,'confidence':0.0,'entry_zone':None,'loss_zone_penalty':0.0,'reasons':[reason],**extra}
        risk=self.db.risk_status(self.cfg.daily_loss_limit,self.cfg.cooldown_losses,self.cfg.cooldown_minutes,now)
        if risk['loss_total']>=self.cfg.daily_loss_limit:return no('daily_loss_limit_reached',risk=risk)
        if risk['cooldown_until']>now:return no('loss_streak_cooldown',risk=risk)
        if len(cs)<self.cfg.min_1m_candles:return no('insufficient_closed_1m_candles',available_1m_candles=len(cs),required_1m_candles=self.cfg.min_1m_candles)
        if now-cs[-1].ts>self.cfg.max_tick_age_sec:return no('stale_candle_feed')
        if any(cs[i].ts-cs[i-1].ts!=60 for i in range(len(cs)-5,len(cs))):return no('missing_or_delayed_1m_candle')
        if len({(c.open,c.high,c.low,c.close) for c in cs[-self.cfg.frozen_candles:]})==1:return no('frozen_candles')
        atr=_atr(cs)
        if not atr or atr<=0:return no('atr_unavailable')
        if abs(cs[-1].close-cs[-2].close)>atr*self.cfg.max_gap_atr:return no('abnormal_price_gap')
        if payout_pct is None or not _finite(payout_pct) or payout_pct<self.cfg.min_payout_pct:return no('payout_missing_or_below_minimum',payout_pct=payout_pct)
        m5=resample_5m(cs)
        if len(m5)<self.cfg.min_5m_candles:return no('insufficient_closed_5m_candles',available_resampled_5m_candles=len(m5),required_5m_candles=self.cfg.min_5m_candles)
        # 5m structure; only completed bars enter calculations.
        cl5=[x.close for x in m5]; e20=_ema(cl5,20);e50=_ema(cl5,50)
        if not e20 or not e50:return no('higher_timeframe_indicators_unavailable')
        trend='CALL' if e20[-1]>e50[-1] and cl5[-1]>e20[-1] else 'PUT' if e20[-1]<e50[-1] and cl5[-1]<e20[-1] else 'RANGE'
        cl=[x.close for x in cs];hi=[x.high for x in cs];lo=[x.low for x in cs]
        e20_1=_ema(cl,20)[-1];e50_1=_ema(cl,50)[-1];rsi=_rsi(cl);macd=_macd(cl);stoch=_stoch(cs);bb=_bollinger(cl);patterns=_patterns(cs,atr)
        if None in (rsi,stoch,macd,bb):return no('indicator_data_unavailable')
        recent=cs[-40:];price_now=cs[-1].close
        swing_lows=[recent[i].low for i in range(1,len(recent)-1) if recent[i].low<=recent[i-1].low and recent[i].low<=recent[i+1].low and recent[i].low<=price_now]
        swing_highs=[recent[i].high for i in range(1,len(recent)-1) if recent[i].high>=recent[i-1].high and recent[i].high>=recent[i+1].high and recent[i].high>=price_now]
        support=max(swing_lows) if swing_lows else min(x.low for x in recent)
        resistance=min(swing_highs) if swing_highs else max(x.high for x in recent)
        magnitude=10**math.floor(math.log10(cs[-1].close)) if cs[-1].close>0 else 1
        step=magnitude/100 if cs[-1].close<10 else magnitude/10
        round_level=round(cs[-1].close/step)*step
        mom=cl[-1]-cl[-4]; momentum_side='CALL' if mom>0 else 'PUT' if mom<0 else 'NONE'
        strong=abs(mom)>atr*1.7
        last=cs[-1]; body=abs(last.close-last.open);rng=max(last.high-last.low,1e-12)
        exhaustion=rng>atr*2.4 and body/rng<.35
        pscore={'trend':1 if trend=='CALL' else -1 if trend=='PUT' else 0,
                'ema':1 if e20_1>e50_1 else -1 if e20_1<e50_1 else 0,
                'rsi':1 if 52<rsi<72 else -1 if 28<rsi<48 else 0,
                'macd':1 if macd[0]>macd[1] else -1 if macd[0]<macd[1] else 0,
                'stoch':1 if stoch>55 else -1 if stoch<45 else 0}
        regime='TREND' if trend!='RANGE' else 'RANGE'
        votes=sum(v*self.db.feature_weight(regime,k) for k,v in pscore.items());side='CALL' if votes>=3 else 'PUT' if votes<=-3 else 'NO_TRADE'
        aligned=[p for p in patterns if p['side']==side]
        if aligned: votes += (1 if side=='CALL' else -1)*min(1.5,max(p['quality'] for p in aligned))
        confidence=_clamp(.50+abs(votes)*.075)
        regime='TREND' if trend!='RANGE' else 'RANGE'
        zone_score,hits=self.db.zone_score(asset,last.close,atr,now,self.cfg.loss_zone_half_life_hours,self.cfg.loss_zone_atr) if self.use_loss_memory else (0.0,0)
        threshold=self.cfg.min_confidence+zone_score*.18
        reasons=[f'5m_trend={trend}',f'RSI={rsi:.1f}',f'Stochastic={stoch:.1f}',f'MACD={macd[0]-macd[1]:.8g}',f'pattern_count={len(patterns)}']
        if exhaustion:return no('exhaustion_candle',regime=regime,indicators={'atr':atr})
        if strong and side!='NO_TRADE' and side!=momentum_side and not any(p['side']==side and p['quality']>=.7 for p in patterns):return no('counter_momentum_without_confirmation',regime=regime)
        if side=='NO_TRADE' or confidence<threshold:return no('confidence_or_confluence_below_threshold',confidence=round(confidence,4),threshold=round(threshold,4),regime=regime)
        if zone_score>=self.cfg.loss_zone_block_score:return no('loss_zone_high_risk',loss_zone_penalty=round(zone_score,4),nearby_loss_zones=hits,regime=regime)
        # Risk-zone proximity forces a confirmed close: this evaluation itself uses a closed candle.
        reasons += [f'loss_zone_hits={hits}',f'loss_zone_penalty={zone_score:.3f}']
        pattern=max(aligned,key=lambda x:x['quality']) if aligned else None
        entry={'low':round(last.close-atr*.15,8),'high':round(last.close+atr*.15,8),'reference':round(last.close,8)}
        features={**pscore,'atr':atr,'rsi':rsi,'stoch':stoch,'macd_delta':macd[0]-macd[1],'pattern_quality':pattern['quality'] if pattern else 0.0}
        ml_probability=None
        if self.ml_model is not None and self.ml_features:
            try:
                vector=[[float(features.get(k,0.0) or 0.0) for k in self.ml_features]]
                ml_probability=float(self.ml_model.predict(vector)[0])
                confidence=min(confidence,ml_probability)
                if ml_probability<self.cfg.min_confidence:
                    return no('optional_ml_probability_below_threshold',ml_probability=round(ml_probability,4),regime=regime)
            except Exception as exc:
                return no('optional_ml_inference_error',ml_error=type(exc).__name__)
        return {'asset':asset,'signal':side,'expiry_candles':self.cfg.expiry_candles,'confidence':round(confidence,4),'entry_zone':entry,
          'loss_zone_penalty':round(zone_score,4),'reasons':reasons,'pattern':pattern['name'] if pattern else None,'regime':regime,
          'payout_pct':float(payout_pct),'atr':atr,'features':features,'ml_probability':ml_probability,'indicators':{'ema20_1m':e20_1,'ema50_1m':e50_1,'ema20_5m':e20[-1],'ema50_5m':e50[-1],'atr':atr,'rsi':rsi,'stochastic':stoch,'macd':macd,'bollinger':bb,'support':support,'resistance':resistance,'round_number':round_level},'closed_candle_ts':last.ts}
