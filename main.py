# ============================================================
# main.py — OTC Pulse Bot (FIXED & ENHANCED)
# Part 1: Imports, Config, DB, Data Classes
# ============================================================
import asyncio
import bisect
import base64
import contextvars
import hmac
import html
import io
import json
import os
import re
import secrets
import sqlite3
import threading
import time
from collections import Counter, OrderedDict, deque
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone

import numpy as np
import websockets
from otc_engine import EngineConfig, LossZoneDB, OTCSignalEngine
from aiohttp import web
from telegram import InlineKeyboardButton, InlineKeyboardMarkup, Update
from telegram.error import BadRequest
from telegram.ext import (
    Application, CallbackQueryHandler, CommandHandler,
    ApplicationHandlerStop, MessageHandler, TypeHandler,
    ContextTypes, filters,
)

# ================== تحميل .env ==================
_env_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".env")
if os.path.exists(_env_path):
    with open(_env_path, "r", encoding="utf-8-sig") as _f:
        for _line in _f:
            _key, _sep, _val = _line.strip().partition("=")
            _val = _val.strip().strip('"').strip("'")
            if _sep and _val and not _key.startswith("#"):
                os.environ[_key.strip()] = _val

# ================== الإعدادات ==================
WS_URL = os.getenv("WS_URL", "wss://demo-api-eu.po.market/socket.io/?EIO=4&transport=websocket")
ORIGIN = os.getenv("WS_ORIGIN", "https://pocketoption.com")
SYMBOL = os.getenv("SYMBOL", "EURUSD_otc")
SYMBOLS = [s.strip() for s in os.getenv("SYMBOLS", "EURUSD_otc,USDJPY_otc,GBPUSD_otc,AUDUSD_otc").split(",") if s.strip().lower().endswith("_otc")]
if not SYMBOLS: raise RuntimeError("OTC Pulse replacement engine requires at least one *_otc symbol in SYMBOLS")
DB_PATH = os.getenv("DB_PATH", "candles.db")
BOT_TOKEN = os.getenv("BOT_TOKEN", "")
CHAT_ID = os.getenv("CHAT_ID", "")
BOT_USERNAME = os.getenv("BOT_USERNAME", "Bo50bot")
BOT_DISPLAY_NAME = os.getenv("BOT_DISPLAY_NAME", "OTC Pulse")
PROXY_URL = os.getenv("PROXY_URL", "")
USER_AGENT = os.getenv("WS_USER_AGENT", "Mozilla/5.0 (Linux; Android 14; Mobile) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36")

MACD_FAST = int(os.getenv("MACD_FAST", "8"))
MACD_SLOW = int(os.getenv("MACD_SLOW", "21"))
MACD_SIGNAL = int(os.getenv("MACD_SIGNAL", "9"))
TRADE_DURATION_SEC = int(os.getenv("TRADE_DURATION_SEC", "60"))
AUTO_TRADE_DEFAULT = os.getenv("AUTO_TRADE_ENABLED", "0") == "1"
TRADE_AMOUNT = float(os.getenv("TRADE_AMOUNT", "1.0"))
IS_DEMO = int(os.getenv("IS_DEMO", "1"))
DEFAULT_UID = int(os.getenv("UID", "98898902"))
MIN_SECONDS_BETWEEN_TRADES = int(os.getenv("MIN_SECONDS_BETWEEN_TRADES", "90"))
MAX_DAILY_TRADES = int(os.getenv("MAX_DAILY_TRADES", "12"))
MAX_CONSECUTIVE_LOSSES = int(os.getenv("MAX_CONSECUTIVE_LOSSES", "2"))
LOSS_COOLDOWN_SEC = int(os.getenv("LOSS_COOLDOWN_SEC", "600"))
SAVE_RAW_TICKS = os.getenv("SAVE_RAW_TICKS", "0") == "1"
REQUIRE_SERVER_DEAL_CONFIRM = os.getenv("REQUIRE_SERVER_DEAL_CONFIRM", "1") == "1"
LOG_RAW_ORDER_FRAMES = os.getenv("LOG_RAW_ORDER_FRAMES", "1") == "1"
DUMP_ACCOUNT_FRAMES = os.getenv("DUMP_ACCOUNT_FRAMES", "1") == "1"
DISPLAY_TZ_OFFSET_HOURS = int(os.getenv("DISPLAY_TZ_OFFSET_HOURS", "3"))
TZ_DISPLAY = timezone(timedelta(hours=DISPLAY_TZ_OFFSET_HOURS))
TIMEFRAME_SEC = int(os.getenv("TIMEFRAME_SEC", "60"))
HISTORY_OFFSETS = tuple(int(x) for x in os.getenv("HISTORY_OFFSETS", "0,200,400,600").split(","))
SESSION_FILE = os.getenv("SESSION_FILE", "session.txt")
HISTORY_TFS = tuple(int(x) for x in os.getenv("HISTORY_TFS", "60,300,900,1800,3600").split(",") if x.strip().isdigit())
PATTERN_ENABLED = os.getenv("PATTERN_ENABLED", "1") == "1"
KNOWN_FAKE_BALANCES = set()
BALANCE_HINT_KEYS = ("demobalance", "realbalance", "wallet", "cash", "equity", "portfolio", "accountbalance", "updatebalance", "balancechanged")
BAD_REQUEST_ID = 2147483647
# Replacement engine is fixed to closed 1m execution candles and 5m context.
CONFIG = {"timeframe_sec": 60, "history_tfs": tuple(sorted(set((60, 300) + HISTORY_TFS)))}
OTC_ENGINE_DB_PATH = os.getenv("OTC_ENGINE_DB", "otc_engine.sqlite3")
OTC_EXPIRY_CANDLES = int(os.getenv("OTC_EXPIRY_CANDLES", "2"))
OTC_SHADOW_MODE = os.getenv("OTC_SHADOW_MODE", "0") == "1"
if OTC_EXPIRY_CANDLES not in (2, 3): OTC_EXPIRY_CANDLES = 2
OTC_ENGINE_CONFIG = EngineConfig(
    min_payout_pct=float(os.getenv("MIN_PAYOUT_PCT", "80")),
    min_confidence=float(os.getenv("OTC_MIN_CONFIDENCE", "0.68")),
    max_tick_age_sec=float(os.getenv("OTC_MAX_CANDLE_AGE_SEC", "95")),
    max_gap_atr=float(os.getenv("OTC_MAX_GAP_ATR", "5")),
    loss_zone_atr=float(os.getenv("OTC_LOSS_ZONE_ATR", "0.65")),
    loss_zone_block_score=float(os.getenv("OTC_LOSS_ZONE_BLOCK_SCORE", "0.78")),
    loss_zone_half_life_hours=float(os.getenv("OTC_LOSS_ZONE_HALF_LIFE_HOURS", "72")),
    daily_loss_limit=float(os.getenv("OTC_DAILY_LOSS_LIMIT", "3.0")),
    cooldown_losses=int(os.getenv("OTC_COOLDOWN_LOSSES", "2")),
    cooldown_minutes=int(os.getenv("OTC_COOLDOWN_MINUTES", "15")),
    expiry_candles=OTC_EXPIRY_CANDLES,
    min_1m_candles=int(os.getenv("OTC_MIN_1M_CANDLES", "300")),
    min_5m_candles=int(os.getenv("OTC_MIN_5M_CANDLES", "60")),
)
_OTC_DB = None
_OTC_ENGINE = None

# ================== دوال مساعدة ==================
def h(v) -> str:
    return html.escape(str(v), quote=False)

def fmt(v, digits=5):
    return f"{v:.{digits}f}" if isinstance(v, (int, float)) else "—"

def esc(s=None) -> str:
    return html.escape(str(s) if s is not None else "", quote=False)

def _safe_float(v, default=0.0):
    try: return float(v)
    except (TypeError, ValueError): return default

def _safe_int(v, default=0):
    try: return int(v)
    except (TypeError, ValueError): return default

# ================== نظام وسائط الكليشات ==================
WELCOME_MEDIA_FILE = os.getenv("WELCOME_MEDIA_FILE", "welcome_media.json")

WELCOME_MEDIA_CARDS = {
    "welcome":       {"name": "كليشة الترحيب",          "desc": "تظهر عند إرسال /start وعند الرجوع للقائمة الرئيسية."},
    "signal":        {"name": "كليشة الإشارة",          "desc": "تظهر عند إرسال إشارة تداول جديدة."},
    "future":        {"name": "كليشة الشمعة المستقبلية", "desc": "تظهر عند عرض الشمعة المستقبلية."},
    "trade_result":  {"name": "كليشة نتيجة الصفقة",     "desc": "تظهر عند إغلاق صفقة (ربح أو خسارة)."},
    "account_info":  {"name": "كليشة الحساب",           "desc": "تظهر عند عرض معلومات الحساب."},
    "stats":         {"name": "كليشة الإحصائيات",       "desc": "تظهر عند عرض إحصائيات الأداء."},
    "status":        {"name": "كليشة الحالة",           "desc": "تظهر عند عرض حالة النظام."},
    "backtest":      {"name": "كليشة Backtest",         "desc": "تظهر مع نتائج الاختبار التاريخي."},
    "notice":        {"name": "كليشة الإشعارات العامة",  "desc": "تظهر مع الإشعارات العامة."},
}

# ================== الشمعة المستقبلية + MTF + EV ==================
FUTURE_CANDLE_ENABLED = os.getenv("FUTURE_CANDLE_ENABLED", "1") == "1"
FUTURE_MIN_CONFIDENCE = float(os.getenv("FUTURE_MIN_CONFIDENCE", "78.0"))
FUTURE_MIN_MODEL_AGREEMENT = int(os.getenv("FUTURE_MIN_MODEL_AGREEMENT", "2"))
FUTURE_TOTAL_MODELS = 8
FUTURE_MIN_ANALOG_SAMPLES = int(os.getenv("FUTURE_MIN_ANALOG_SAMPLES", "8"))
FUTURE_ANALOG_LOOKBACK = int(os.getenv("FUTURE_ANALOG_LOOKBACK", "400"))
FUTURE_ANALOG_WINDOW = int(os.getenv("FUTURE_ANALOG_WINDOW", "12"))
FUTURE_ANALOG_K = int(os.getenv("FUTURE_ANALOG_K", "20"))
FUTURE_ADAPTIVE_FLOOR = float(os.getenv("FUTURE_ADAPTIVE_FLOOR", "72.0"))
FUTURE_ADAPTIVE_CEIL = float(os.getenv("FUTURE_ADAPTIVE_CEIL", "88.0"))
FUTURE_CALIBRATION_FILE = os.getenv("FUTURE_CALIBRATION_FILE", "future_calibration.json")
FUTURE_CALIBRATION_WINDOW = int(os.getenv("FUTURE_CALIBRATION_WINDOW", "60"))
FUTURE_VETO_ON_CONFLICT = os.getenv("FUTURE_VETO_ON_CONFLICT", "1") == "1"
FUTURE_VETO_ON_LOW_VOL = os.getenv("FUTURE_VETO_ON_LOW_VOL", "1") == "1"
FUTURE_VETO_ON_SPIKE = os.getenv("FUTURE_VETO_ON_SPIKE", "1") == "1"
FUTURE_VETO_ON_ANALOG_WEAK = os.getenv("FUTURE_VETO_ON_ANALOG_WEAK", "1") == "1"
FUTURE_LOG_TO_DB = os.getenv("FUTURE_LOG_TO_DB", "1") == "1"

MTF_ENABLED = os.getenv("MTF_ENABLED", "1") == "1"
MTF_TFS = tuple(int(x) for x in os.getenv("MTF_TFS", "300,900").split(",") if x.strip().isdigit())

EV_GATE_ENABLED = os.getenv("EV_GATE_ENABLED", "1") == "1"
PAYOUT_PCT = float(os.getenv("PAYOUT_PCT", "92.0"))
EV_MARGIN_PCT = float(os.getenv("EV_MARGIN_PCT", "4.0"))
EV_WINDOW = int(os.getenv("EV_WINDOW", "50"))
EV_MIN_SAMPLES = int(os.getenv("EV_MIN_SAMPLES", "12"))

BACKTEST_CANDLES = int(os.getenv("BACKTEST_CANDLES", "150"))
BACKTEST_MIN_CONFIDENCE = float(os.getenv("BACKTEST_MIN_CONFIDENCE", "68.0"))
BACKTEST_SLIPPAGE_ATR_MULT = float(os.getenv("BACKTEST_SLIPPAGE_ATR_MULT", "0.05"))
ABLATION_CANDLES = int(os.getenv("ABLATION_CANDLES", "70"))
BUILD_FUTURE_LOW_VOL_ATR_MULT = float(os.getenv("BUILD_FUTURE_LOW_VOL_ATR_MULT", "1.15"))
ENSEMBLE_MIN_CONF_FOR_AGREEMENT = float(os.getenv("ENSEMBLE_MIN_CONF_FOR_AGREEMENT", "50.0"))

# ================== العقل المتعلّم + الحرس ==================
ONLINE_WEIGHTS_ENABLED = os.getenv("ONLINE_WEIGHTS_ENABLED", "0") == "1"
ONLINE_WEIGHTS_FILE = os.getenv("ONLINE_WEIGHTS_FILE", "online_weights.json")
ONLINE_WEIGHTS_MIN_TRADES = int(os.getenv("ONLINE_WEIGHTS_MIN_TRADES", "200"))
WEIGHT_LR = float(os.getenv("WEIGHT_LR", "0.08"))
WEIGHT_MIN = float(os.getenv("WEIGHT_MIN", "0.4"))
WEIGHT_MAX = float(os.getenv("WEIGHT_MAX", "2.6"))
CALIBRATION_BY_REGIME = os.getenv("CALIBRATION_BY_REGIME", "1") == "1"
CALIBRATION_BY_HOUR = os.getenv("CALIBRATION_BY_HOUR", "1") == "1"
CALIBRATION_BY_DOW = os.getenv("CALIBRATION_BY_DOW", "1") == "1"

GUARD_ENABLED = os.getenv("GUARD_ENABLED", "1") == "1"
GUARD_MAX_TICK_AGE_SEC = float(os.getenv("GUARD_MAX_TICK_AGE_SEC", "8.0"))
GUARD_MAX_PRICE_JUMP_ATR = float(os.getenv("GUARD_MAX_PRICE_JUMP_ATR", "6.0"))
GUARD_VOL_SPIKE_MULT = float(os.getenv("GUARD_VOL_SPIKE_MULT", "2.5"))

# ================== العائد + التبديل التلقائي + قفل الأرباح ==================
MIN_PAYOUT_PCT = float(os.getenv("MIN_PAYOUT_PCT", "80.0"))
ASSET_PAYOUT_FILE = os.getenv("ASSET_PAYOUT_FILE", "asset_payouts.json")
AUTO_SWITCH_PAIR_ENABLED = os.getenv("AUTO_SWITCH_PAIR_ENABLED", "1") == "1"
AUTO_SWITCH_MIN_PAYOUT = float(os.getenv("AUTO_SWITCH_MIN_PAYOUT", "80.0"))
PAYOUT_HYSTERESIS_PCT = float(os.getenv("PAYOUT_HYSTERESIS_PCT", "5.0"))
PAYOUT_LOW_PERSIST_SEC = float(os.getenv("PAYOUT_LOW_PERSIST_SEC", "120.0"))
PAYOUT_LOW_NOTIFY_COOLDOWN_SEC = float(os.getenv("PAYOUT_LOW_NOTIFY_COOLDOWN_SEC", "600.0"))
PROFIT_LOCK_ENABLED = os.getenv("PROFIT_LOCK_ENABLED", "1") == "1"
PROFIT_TARGET_USD = float(os.getenv("PROFIT_TARGET_USD", "0"))
PROFIT_TARGET_PCT = float(os.getenv("PROFIT_TARGET_PCT", "0"))
DAILY_LOSS_LIMIT_PCT = float(os.getenv("DAILY_LOSS_LIMIT_PCT", "0"))
ACCOUNT_GUARD_FILE = os.getenv("ACCOUNT_GUARD_FILE", "account_guard.json")

# ================== Micro-Confirmation Entry (MCE) ==================
MCE_ENABLED = os.getenv("MCE_ENABLED", "0") == "1"
MCE_WINDOW_SEC = float(os.getenv("MCE_WINDOW_SEC", "6.0"))
MCE_MIN_WAIT_SEC = float(os.getenv("MCE_MIN_WAIT_SEC", "2.0"))
MCE_MIN_MOVE_ATR = float(os.getenv("MCE_MIN_MOVE_ATR", "0.08"))
MCE_MAX_ADVERSE_ATR = float(os.getenv("MCE_MAX_ADVERSE_ATR", "0.20"))

# ================== إعدادات تحسين الأداء والأمان ==================
MSG_ALIAS_MAX = int(os.getenv("MSG_ALIAS_MAX", "1000"))
WS_STALE_SEC = float(os.getenv("WS_STALE_SEC", "40.0"))  # legacy compatibility
# Tick inactivity is a warning; message inactivity is used for connection suspicion/death.
WS_WARN_SEC = float(os.getenv("WS_WARN_SEC", "40.0"))
WS_SUSPECT_SEC = float(os.getenv("WS_SUSPECT_SEC", "180.0"))
WS_DEAD_SEC = float(os.getenv("WS_DEAD_SEC", "300.0"))
AWAITING_STALE_SEC = float(os.getenv("AWAITING_STALE_SEC", "5.0"))
ANALYTICS_INTERVAL_SEC = int(os.getenv("ANALYTICS_INTERVAL_SEC", "1800"))
AUTO_BAN_ENABLED = os.getenv("AUTO_BAN_ENABLED", "1") == "1"
AUTO_BAN_MIN_SAMPLES = int(os.getenv("AUTO_BAN_MIN_SAMPLES", "20"))
AUTO_BAN_DROP_PCT = float(os.getenv("AUTO_BAN_DROP_PCT", "10.0"))
AUTO_SWITCH_STRATEGY_ENABLED = os.getenv("AUTO_SWITCH_STRATEGY_ENABLED", "0") == "1"
STATS_CACHE_TTL = float(os.getenv("STATS_CACHE_TTL", "10.0"))

# ================== إدارة الجلسة ==================
def _extract_session_value(raw: str) -> str:
    if not raw: return ""
    s = raw.strip()
    if s.startswith("42"): s = s[2:].strip()
    if s.startswith("[") or s.startswith("{"):
        try:
            data = json.loads(s)
            if isinstance(data, list) and len(data) >= 2 and isinstance(data[1], dict):
                v = data[1].get("session")
                if v: return str(v).strip()
            if isinstance(data, dict):
                v = data.get("session")
                if v: return str(v).strip()
        except Exception: pass
    return s.strip().strip('"\' ')

def _read_session() -> str:
    if os.path.exists(SESSION_FILE):
        try:
            with open(SESSION_FILE, "r", encoding="utf-8") as f:
                v = f.read().strip()
                if v:
                    clean = _extract_session_value(v)
                    if clean and clean != v:
                        try:
                            with open(SESSION_FILE, "w", encoding="utf-8") as wf: wf.write(clean)
                        except Exception: pass
                    if clean: return clean
        except Exception as exc: print(f"[SESSION-READ-FILE-ERR] {exc}")
    env_val = _extract_session_value(os.getenv("SESSION", "").strip())
    return env_val if env_val else "ddg0i2phipdqo3pg76ctbdj0je"

def _write_session(new_session: str) -> None:
    try:
        clean = _extract_session_value(new_session)
        with open(SESSION_FILE, "w", encoding="utf-8") as f: f.write(clean)
        print(f"[SESSION-SAVED] {clean[:6]}...{clean[-4:]}")
    except Exception as exc: print(f"[SESSION-WRITE-ERR] {exc}")

def build_auth_json() -> str:
    return json.dumps(["auth", {
        "session": _read_session(), "isDemo": IS_DEMO, "uid": DEFAULT_UID,
        "platform": 9, "isFastHistory": True, "isOptimized": True,
    }], separators=(",", ":"))

HEX_RE = re.compile(r"^[0-9a-fA-F]+$")
B64_RE = re.compile(r"^[A-Za-z0-9+/=]+$")

# ================== البيانات ==================
@dataclass
class Tick:
    symbol: str
    price: float
    ts: float

@dataclass
class FutureCandle:
    symbol: str
    open_p: float
    high_p: float
    low_p: float
    close_p: float
    direction: str
    confidence: float
    body_pct: float
    range_pct: float
    model_votes: dict
    agreement: int
    vetoes: list
    adaptive_threshold: float
    analog_hit_rate: float
    analog_samples: int
    ts: float
    id: int | None = None
    mtf_info: dict | None = None
    ev_info: dict | None = None
    regime: str = "RANGE"
    guard_info: dict | None = None
    payout_pct: float | None = None

TRADE_RESET_FILE = "trade_reset.txt"

def _trade_reset_ts() -> float:
    try:
        with open(TRADE_RESET_FILE, encoding="utf-8") as f: return float(f.read().strip())
    except (OSError, ValueError): return 0.0

def _set_trade_reset_ts() -> None:
    try:
        with open(TRADE_RESET_FILE, "w", encoding="utf-8") as f: f.write(str(time.time()))
    except OSError as exc: print(f"[TRADE-RESET-ERR] {exc}")

def reset_trade_counters() -> None:
    STATE.daily_trades = 0; STATE.consecutive_losses = 0; STATE.cooldown_until_ts = 0.0
    STATE.last_trade_ts = 0.0; STATE.pending_entry = None; STATE.awaiting_ack_trades.clear()
    _set_trade_reset_ts()

class CandleStore:
    _instance = None
    _init_lock = threading.RLock()

    def __new__(cls, db_path=DB_PATH):
        with cls._init_lock:
            if cls._instance is None:
                obj = super().__new__(cls)
                obj._db_lock = threading.RLock()
                obj.conn = sqlite3.connect(db_path, check_same_thread=False, timeout=45.0)
                obj.conn.execute("PRAGMA journal_mode=WAL")
                obj.conn.execute("PRAGMA synchronous=NORMAL")
                obj.conn.execute("PRAGMA busy_timeout=30000")
                obj.conn.execute("PRAGMA wal_autocheckpoint=1000")
                try:
                    cols = [r[1] for r in obj.conn.execute("PRAGMA table_info(candles)").fetchall()]
                    if cols and "period" not in cols:
                        obj.conn.execute("ALTER TABLE candles RENAME TO candles_old")
                        obj.conn.execute("""CREATE TABLE candles (
                            symbol TEXT NOT NULL, bucket_ts INTEGER NOT NULL, period INTEGER NOT NULL DEFAULT 60,
                            open REAL NOT NULL, high REAL NOT NULL, low REAL NOT NULL, close REAL NOT NULL, ticks INTEGER NOT NULL,
                            PRIMARY KEY (symbol, bucket_ts, period))""")
                        obj.conn.execute("""INSERT OR IGNORE INTO candles (symbol, bucket_ts, period, open, high, low, close, ticks)
                            SELECT symbol, bucket_ts, 60, open, high, low, close, ticks FROM candles_old""")
                        obj.conn.execute("DROP TABLE candles_old"); obj.conn.commit()
                    elif not cols:
                        obj.conn.execute("""CREATE TABLE candles (
                            symbol TEXT NOT NULL, bucket_ts INTEGER NOT NULL, period INTEGER NOT NULL DEFAULT 60,
                            open REAL NOT NULL, high REAL NOT NULL, low REAL NOT NULL, close REAL NOT NULL, ticks INTEGER NOT NULL,
                            PRIMARY KEY (symbol, bucket_ts, period))""")
                except Exception as exc: print(f"[DB-MIGRATE-ERR] {exc}")
                obj.conn.execute("""CREATE TABLE IF NOT EXISTS ticks (
                    id INTEGER PRIMARY KEY AUTOINCREMENT, symbol TEXT NOT NULL, price REAL NOT NULL, ts REAL NOT NULL)""")
                obj.conn.execute("""CREATE TABLE IF NOT EXISTS signals (
                    id INTEGER PRIMARY KEY AUTOINCREMENT, symbol TEXT NOT NULL, side TEXT NOT NULL, strength TEXT NOT NULL,
                    price REAL, macd REAL, macd_signal REAL, ma_fast REAL, ma_slow REAL, ts REAL, manual INTEGER DEFAULT 0)""")
                obj.conn.execute("""CREATE TABLE IF NOT EXISTS trades (
                    id INTEGER PRIMARY KEY AUTOINCREMENT, request_id TEXT UNIQUE, symbol TEXT NOT NULL, side TEXT NOT NULL,
                    amount REAL NOT NULL, duration_sec INTEGER NOT NULL, is_demo INTEGER NOT NULL,
                    entry_price REAL NOT NULL, exit_price REAL, result TEXT DEFAULT 'PENDING',
                    regime TEXT DEFAULT 'UNKNOWN', reason TEXT DEFAULT '',
                    opened_ts REAL NOT NULL, settled_ts REAL)""")
                obj.conn.execute("""CREATE TABLE IF NOT EXISTS future_candles (
                    id INTEGER PRIMARY KEY AUTOINCREMENT, symbol TEXT NOT NULL, predicted_side TEXT NOT NULL,
                    confidence REAL NOT NULL, agreement INTEGER NOT NULL,
                    open_p REAL, high_p REAL, low_p REAL, close_p REAL,
                    actual_close REAL, actual_side TEXT, correct INTEGER,
                    vetoes TEXT, model_votes TEXT, ts REAL NOT NULL, settled_ts REAL)""")
                obj.conn.execute("""CREATE TABLE IF NOT EXISTS equity_curve (
                    id INTEGER PRIMARY KEY AUTOINCREMENT, ts REAL NOT NULL, balance REAL NOT NULL,
                    reason TEXT, trade_id INTEGER)""")
                obj.conn.execute("""CREATE TABLE IF NOT EXISTS exec_log (
                    req TEXT PRIMARY KEY, delay REAL, signal_price REAL, server_price REAL, side TEXT)""")
                obj.conn.execute("""CREATE TABLE IF NOT EXISTS shadow (
                    name TEXT, symbol TEXT, hour INTEGER, result TEXT, breakeven REAL, ts REAL)""")
                try:
                    tcols = [r[1] for r in obj.conn.execute("PRAGMA table_info(trades)").fetchall()]
                    additions = [
                        ("regime", "TEXT DEFAULT 'UNKNOWN'"),
                        ("reason", "TEXT DEFAULT ''"),
                        ("payout_pct", "REAL DEFAULT 0"),
                        ("pnl_usd", "REAL DEFAULT 0"),
                        ("balance_after", "REAL"),
                        ("future_candle_id", "INTEGER"),
                        ("future_confidence", "REAL"),
                        ("future_agreement", "INTEGER"),
                        ("expected_direction", "TEXT"),
                        ("actual_direction", "TEXT"),
                        ("fc_confidence", "REAL"),
                    ]
                    for col, ddl in additions:
                        if col not in tcols:
                            obj.conn.execute(f"ALTER TABLE trades ADD COLUMN {col} {ddl}")
                except Exception: pass
                try:
                    fcols = [r[1] for r in obj.conn.execute("PRAGMA table_info(future_candles)").fetchall()]
                    if "regime" not in fcols: obj.conn.execute("ALTER TABLE future_candles ADD COLUMN regime TEXT DEFAULT 'UNKNOWN'")
                    if "actual_high" not in fcols: obj.conn.execute("ALTER TABLE future_candles ADD COLUMN actual_high REAL")
                    if "actual_low" not in fcols: obj.conn.execute("ALTER TABLE future_candles ADD COLUMN actual_low REAL")
                    if "payout_pct" not in fcols: obj.conn.execute("ALTER TABLE future_candles ADD COLUMN payout_pct REAL DEFAULT 0")
                except Exception: pass
                obj.conn.execute("CREATE INDEX IF NOT EXISTS idx_candles_symbol_period_ts ON candles(symbol, period, bucket_ts DESC)")
                obj.conn.execute("CREATE INDEX IF NOT EXISTS idx_trades_symbol_result ON trades(symbol, result)")
                obj.conn.execute("CREATE INDEX IF NOT EXISTS idx_trades_opened_ts ON trades(opened_ts)")
                obj.conn.execute("CREATE INDEX IF NOT EXISTS idx_future_symbol_ts ON future_candles(symbol, ts DESC)")
                obj.conn.execute("CREATE INDEX IF NOT EXISTS idx_signals_ts ON signals(ts)")
                obj.conn.execute("CREATE INDEX IF NOT EXISTS idx_ticks_symbol_ts ON ticks(symbol, ts)")
                obj.conn.execute("CREATE INDEX IF NOT EXISTS idx_shadow_name_result ON shadow(name, result)")
                obj.conn.commit(); cls._instance = obj
            return cls._instance

    def _exec_retry(self, fn, label="DB"):
        last_exc = None
        for attempt in range(5):
            try:
                with self._db_lock: return fn()
            except sqlite3.OperationalError as exc:
                last_exc = exc
                if "locked" in str(exc).lower() or "busy" in str(exc).lower():
                    time.sleep(0.15 * (attempt + 1)); continue
                raise
        print(f"[{label}-ERR] {last_exc}"); return None

    def save_tick(self, tick: Tick):
        if not SAVE_RAW_TICKS: return
        def _op():
            self.conn.execute("INSERT INTO ticks(symbol, price, ts) VALUES (?, ?, ?)", (tick.symbol, tick.price, tick.ts))
            if int(tick.ts) % 15 == 0: self.conn.commit()
        self._exec_retry(_op, "TICK")

    def save_candle(self, symbol, bucket_ts, open_p, high_p, low_p, close_p, ticks, period=60):
        def _op():
            self.conn.execute("""INSERT INTO candles (symbol, bucket_ts, period, open, high, low, close, ticks)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(symbol, bucket_ts, period) DO UPDATE SET
                    high = MAX(high, excluded.high),
                    low = MIN(low, excluded.low),
                    close = excluded.close,
                    ticks = ticks + 1""",
                (symbol, int(bucket_ts), int(period), float(open_p), float(high_p), float(low_p), float(close_p), int(ticks)))
            self.conn.commit()
        self._exec_retry(_op, "CANDLE")

    def save_history_candles(self, symbol, timestamps, opens, highs, lows, closes, period=60, replace_older_than_sec=120):
        def _op():
            saved, cutoff = 0, int(time.time()) - replace_older_than_sec
            for ts, o, h, l, c in zip(timestamps, opens, highs, lows, closes):
                try:
                    ts_val = float(ts)
                    if ts_val > 1e12: ts_val /= 1000.0
                    bucket = int(ts_val // period) * period if period > 1 else int(ts_val)
                    if bucket <= 0: continue
                    op = "INSERT OR REPLACE" if bucket < cutoff else "INSERT OR IGNORE"
                    cur = self.conn.execute(f"""{op} INTO candles (symbol, bucket_ts, period, open, high, low, close, ticks)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?)""",
                        (symbol, bucket, int(period), float(o), float(h), float(l), float(c), 0))
                    if cur.rowcount > 0: saved += 1
                except Exception: continue
            self.conn.commit(); return saved
        return self._exec_retry(_op, "HIST") or 0

    def save_history_ticks_as_candles(self, symbol, tick_pairs, period_sec=60, replace_older_than_sec=120):
        if not tick_pairs: return 0
        def _op():
            buckets, cutoff = {}, int(time.time()) - replace_older_than_sec
            for pair in tick_pairs:
                try:
                    if not isinstance(pair, (list, tuple)) or len(pair) < 2: continue
                    ts, price = float(pair[0]), float(pair[1])
                    if ts > 1e12: ts /= 1000.0
                    b = int(ts // period_sec) * period_sec
                    if b not in buckets:
                        buckets[b] = {"open": price, "high": price, "low": price, "close": price, "ticks": 1}
                    else:
                        buckets[b]["high"] = max(buckets[b]["high"], price)
                        buckets[b]["low"] = min(buckets[b]["low"], price)
                        buckets[b]["close"] = price; buckets[b]["ticks"] += 1
                except Exception: continue
            saved = 0
            for b, vals in buckets.items():
                try:
                    op = "INSERT OR REPLACE" if b < cutoff else "INSERT OR IGNORE"
                    cur = self.conn.execute(f"""{op} INTO candles (symbol, bucket_ts, period, open, high, low, close, ticks)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?)""",
                        (symbol, b, int(period_sec), vals["open"], vals["high"], vals["low"], vals["close"], vals["ticks"]))
                    if cur.rowcount > 0: saved += 1
                except Exception: continue
            self.conn.commit(); return saved
        return self._exec_retry(_op, "HIST-TICKS") or 0

    def count_candles(self, symbol, period=None):
        def _op():
            if period is None:
                row = self.conn.execute("SELECT COUNT(*) FROM candles WHERE symbol = ?", (symbol,)).fetchone()
            else:
                row = self.conn.execute("SELECT COUNT(*) FROM candles WHERE symbol = ? AND period = ?", (symbol, int(period))).fetchone()
            return int(row[0]) if row else 0
        return self._exec_retry(_op, "COUNT") or 0

    def count_candles_all_periods(self, symbol):
        def _op():
            rows = self.conn.execute("SELECT period, COUNT(*) FROM candles WHERE symbol = ? GROUP BY period ORDER BY period", (symbol,)).fetchall()
            return {int(r[0]): int(r[1]) for r in rows}
        return self._exec_retry(_op, "COUNT-ALL") or {}

    def load_full_ohlc(self, symbol, limit=250, period=None):
        period = int(period or TIMEFRAME_SEC)
        def _op():
            rows = self.conn.execute("""SELECT open, high, low, close FROM candles
                WHERE symbol = ? AND period = ? ORDER BY bucket_ts DESC LIMIT ?""",
                (symbol, period, limit)).fetchall()
            if not rows:
                empty = np.array([], dtype=np.float64); return empty, empty, empty, empty
            rows_rev = rows[::-1]
            return (
                np.array([float(r[0]) for r in rows_rev], dtype=np.float64),
                np.array([float(r[1]) for r in rows_rev], dtype=np.float64),
                np.array([float(r[2]) for r in rows_rev], dtype=np.float64),
                np.array([float(r[3]) for r in rows_rev], dtype=np.float64),
            )
        res = self._exec_retry(_op, "OHLC")
        if res is None:
            empty = np.array([], dtype=np.float64); return empty, empty, empty, empty
        return res

    def load_last_candles(self, symbol, limit=5, period=None):
        period = int(period or TIMEFRAME_SEC)
        def _op():
            return self.conn.execute("""SELECT bucket_ts, open, high, low, close, ticks
                FROM candles WHERE symbol = ? AND period = ? ORDER BY bucket_ts DESC LIMIT ?""",
                (symbol, period, limit)).fetchall()
        return self._exec_retry(_op, "LAST5") or []

    def load_candles_for_chart(self, symbol, limit=60, period=None):
        period = int(period or TIMEFRAME_SEC)
        def _op():
            rows = self.conn.execute("""SELECT bucket_ts, open, high, low, close, ticks
                FROM candles WHERE symbol = ? AND period = ? ORDER BY bucket_ts DESC LIMIT ?""",
                (symbol, period, limit)).fetchall()
            return rows[::-1]
        return self._exec_retry(_op, "CHART") or []

    def log_signal(self, symbol, side, strength, price, macd, macd_sig, ma_f, ma_s, manual=0):
        def _op():
            self.conn.execute("""INSERT INTO signals(symbol, side, strength, price, macd, macd_signal, ma_fast, ma_slow, ts, manual)
                   VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                (symbol, side, strength, price, macd, macd_sig, ma_f, ma_s, time.time(), manual))
            self.conn.commit()
        self._exec_retry(_op, "SIG")

    def today_signals(self):
        now = datetime.now(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0).timestamp()
        def _op():
            return self.conn.execute("SELECT side, strength, price FROM signals WHERE ts >= ?", (now,)).fetchall()
        return self._exec_retry(_op, "TODAY-SIG") or []

    def insert_trade(self, request_id: str, symbol: str, side: str, amount: float, duration_sec: int,
                     is_demo: int, entry_price: float, regime: str = "UNKNOWN", reason: str = "",
                     payout_pct: float = 0, expected_direction: str = None, fc_confidence: float = None):
        req_str = str(request_id).strip()
        def _op():
            self.conn.execute("""INSERT OR IGNORE INTO trades
                   (request_id, symbol, side, amount, duration_sec, is_demo, entry_price, result, regime, reason,
                    opened_ts, payout_pct, expected_direction, fc_confidence)
                   VALUES (?, ?, ?, ?, ?, ?, ?, 'PENDING', ?, ?, ?, ?, ?, ?)""",
                (req_str, symbol, side, float(amount), int(duration_sec), int(is_demo), float(entry_price),
                 regime, reason, time.time(), float(payout_pct or 0), expected_direction, fc_confidence))
            self.conn.commit()
        self._exec_retry(_op, "TRADE-INSERT")

    def get_trade_result(self, request_id: str):
        req_str = str(request_id).strip()
        def _op():
            row = self.conn.execute("SELECT UPPER(TRIM(result)) FROM trades WHERE CAST(request_id AS TEXT) = ?", (req_str,)).fetchone()
            return row[0] if row else None
        return self._exec_retry(_op, "TRADE-GET")

    def settle_trade(self, request_id: str, exit_price: float, result: str,
                     fallback_meta: dict | None = None, pnl_usd: float = 0.0, balance_after: float = None):
        req_str = str(request_id).strip(); res_u = result.upper()
        def _op():
            cur = self.conn.execute("""UPDATE trades SET exit_price = ?, result = ?, settled_ts = ?,
                   pnl_usd = ?, balance_after = ? WHERE CAST(request_id AS TEXT) = ?""",
                (float(exit_price), res_u, time.time(), float(pnl_usd), balance_after, req_str))
            if cur.rowcount == 0 and fallback_meta:
                self.conn.execute("""INSERT OR REPLACE INTO trades
                       (request_id, symbol, side, amount, duration_sec, is_demo, entry_price, exit_price, result,
                        regime, reason, opened_ts, settled_ts, pnl_usd, balance_after)
                       VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                    (req_str, fallback_meta.get("symbol", SYMBOL), fallback_meta.get("side", "CALL"),
                     float(fallback_meta.get("amount", TRADE_AMOUNT)), int(fallback_meta.get("duration_sec", TRADE_DURATION_SEC)),
                     int(fallback_meta.get("is_demo", IS_DEMO)), float(fallback_meta.get("entry_price", exit_price)),
                     float(exit_price), res_u, fallback_meta.get("regime", "UNKNOWN"), fallback_meta.get("reason", ""),
                     float(fallback_meta.get("opened_ts", time.time())), time.time(), float(pnl_usd), balance_after))
            self.conn.commit(); return True
        return bool(self._exec_retry(_op, "TRADE-SETTLE"))

    def trade_stats(self, symbol: str | None = None):
        def _op():
            if symbol:
                rows = self.conn.execute("SELECT UPPER(TRIM(result)) FROM trades WHERE symbol = ?", (symbol,)).fetchall()
            else:
                rows = self.conn.execute("SELECT UPPER(TRIM(result)) FROM trades").fetchall()
            results = [r[0] for r in rows if r and r[0]]
            wins = sum(1 for r in results if r == "WIN")
            losses = sum(1 for r in results if r == "LOSS")
            ties = sum(1 for r in results if r == "TIE")
            pending = sum(1 for r in results if r == "PENDING")
            decided = wins + losses
            win_rate = (wins / decided * 100.0) if decided > 0 else 0.0
            return {"wins": wins, "losses": losses, "ties": ties, "pending": pending, "decided": decided, "win_rate": win_rate}
        return self._exec_retry(_op, "STATS") or {"wins": 0, "losses": 0, "ties": 0, "pending": 0, "decided": 0, "win_rate": 0.0}

    def recent_trade_results(self, limit=50, strategy="multi"):
        since = _trade_reset_ts()
        def _op():
            last = self.conn.execute("SELECT MAX(opened_ts) FROM trades WHERE opened_ts > ?", (since,)).fetchone()[0]
            if last and time.time() - last > 86400:
                _set_trade_reset_ts(); return []  # يوم كامل بلا صفقات: فك البوابة تلقائياً
            rows = self.conn.execute("""SELECT UPPER(TRIM(result)) FROM trades
                WHERE UPPER(TRIM(result)) IN ('WIN','LOSS','TIE') AND opened_ts > ?
                  AND (CASE WHEN reason IN ('ichi','ma','mtf') THEN reason ELSE 'multi' END) = ?
                ORDER BY id DESC LIMIT ?""", (since, strategy, int(limit))).fetchall()
            return [r[0] for r in rows if r and r[0]]
        return self._exec_retry(_op, "RECENT-RESULTS") or []

    def breakdown_by_symbol_and_side(self):
        def _op():
            rows = self.conn.execute("""SELECT symbol, side, UPPER(TRIM(result)), COUNT(*)
                   FROM trades WHERE UPPER(TRIM(result)) IN ('WIN', 'LOSS', 'TIE')
                   GROUP BY symbol, side, UPPER(TRIM(result))""").fetchall()
            out = {}
            for sym, side, res, cnt in rows:
                d = out.setdefault((sym, side), {"W": 0, "L": 0, "T": 0})
                if res == "WIN": d["W"] += int(cnt)
                elif res == "LOSS": d["L"] += int(cnt)
                elif res == "TIE": d["T"] += int(cnt)
            return out
        return self._exec_retry(_op, "BREAKDOWN") or {}

    def recent_trades(self, limit=50):
        def _op():
            return self.conn.execute("SELECT request_id, symbol, side, amount, result, opened_ts, settled_ts FROM trades ORDER BY id DESC LIMIT ?", (limit,)).fetchall()
        return self._exec_retry(_op, "RECENT-TRADES") or []

    def insert_future_candle(self, fc: "FutureCandle"):
        def _op():
            cur = self.conn.execute("""INSERT INTO future_candles
                   (symbol, predicted_side, confidence, agreement, open_p, high_p, low_p, close_p,
                    vetoes, model_votes, ts, regime, payout_pct)
                   VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                (fc.symbol, fc.direction, float(fc.confidence), int(fc.agreement),
                 float(fc.open_p), float(fc.high_p), float(fc.low_p), float(fc.close_p),
                 json.dumps(fc.vetoes, ensure_ascii=False), json.dumps(fc.model_votes, ensure_ascii=False),
                 float(fc.ts), fc.regime, float(fc.payout_pct or 0)))
            self.conn.commit(); return cur.lastrowid
        return self._exec_retry(_op, "FC-INSERT")

    def record_future_outcome(self, future_id: int, actual_close: float, actual_high: float = None, actual_low: float = None):
        def _op():
            row = self.conn.execute("SELECT predicted_side, open_p FROM future_candles WHERE id = ?", (int(future_id),)).fetchone()
            if not row: return None
            pred_side, pred_open = row[0], float(row[1])
            if actual_close > pred_open: actual_side = "CALL"
            elif actual_close < pred_open: actual_side = "PUT"
            else: actual_side = "TIE"
            correct = None if actual_side == "TIE" else int(pred_side == actual_side)
            self.conn.execute("""UPDATE future_candles SET actual_close = ?, actual_side = ?, correct = ?,
                settled_ts = ?, actual_high = COALESCE(?, actual_high), actual_low = COALESCE(?, actual_low)
                WHERE id = ?""",
                (float(actual_close), actual_side, correct, time.time(), actual_high, actual_low, int(future_id)))
            self.conn.commit()
            return {"predicted": pred_side, "actual": actual_side, "correct": correct}
        return self._exec_retry(_op, "FC-SETTLE")

    def recent_future_candles(self, limit=20):
        def _op():
            return self.conn.execute("""SELECT id, symbol, predicted_side, confidence, agreement, open_p, close_p,
                          actual_close, actual_side, correct, vetoes, ts
                   FROM future_candles ORDER BY id DESC LIMIT ?""", (limit,)).fetchall()
        return self._exec_retry(_op, "FC-RECENT") or []

    def future_accuracy(self, window=60):
        def _op():
            rows = self.conn.execute("SELECT correct FROM future_candles WHERE correct IS NOT NULL ORDER BY id DESC LIMIT ?", (int(window),)).fetchall()
            if not rows: return {"samples": 0, "accuracy": None}
            correct = sum(1 for r in rows if int(r[0]) == 1)
            return {"samples": len(rows), "accuracy": correct / len(rows)}
        return self._exec_retry(_op, "FC-ACC") or {"samples": 0, "accuracy": None}

    def pnl_summary(self, days=1):
        cutoff = time.time() - days * 86400
        def _op():
            row = self.conn.execute("""
                SELECT COUNT(*),
                       SUM(CASE WHEN result='WIN' THEN 1 ELSE 0 END) as wins,
                       SUM(CASE WHEN result='LOSS' THEN 1 ELSE 0 END) as losses,
                       COALESCE(SUM(pnl_usd), 0) as total_pnl,
                       COALESCE(MAX(pnl_usd), 0) as max_win,
                       COALESCE(MIN(pnl_usd), 0) as max_loss,
                       COALESCE(SUM(CASE WHEN pnl_usd > 0 THEN pnl_usd ELSE 0 END), 0) as gross_profit,
                       COALESCE(SUM(CASE WHEN pnl_usd < 0 THEN ABS(pnl_usd) ELSE 0 END), 0) as gross_loss
                FROM trades WHERE opened_ts >= ? AND result IN ('WIN','LOSS')
            """, (cutoff,)).fetchone()
            if not row or not row[0]: return None
            _, wins, losses, total_pnl, max_win, max_loss, gross_profit, gross_loss = row
            decided = wins + losses
            wr = wins / decided * 100 if decided else 0
            profit_factor = gross_profit / gross_loss if gross_loss > 0 else float('inf') if gross_profit > 0 else 0
            return {
                "samples": decided, "wins": wins or 0, "losses": losses or 0,
                "total_pnl": total_pnl or 0, "max_win": max_win or 0, "max_loss": max_loss or 0,
                "win_rate": wr, "profit_factor": profit_factor,
            }
        return self._exec_retry(_op, "PNL") or {}

    def expire_stale_pending_trades(self, max_age_sec=300):
        def _op():
            cutoff = time.time() - max_age_sec
            cur = self.conn.execute("""UPDATE trades SET result='EXPIRED', settled_ts=?
                WHERE result='PENDING' AND opened_ts < ?""", (time.time(), cutoff))
            self.conn.commit(); return cur.rowcount
        return self._exec_retry(_op, "EXPIRE-PENDING") or 0

    def ev_by_symbol_side(self, min_samples=15):
        def _op():
            rows = self.conn.execute("""
                SELECT symbol, side,
                       COUNT(*), SUM(CASE WHEN result='WIN' THEN 1 ELSE 0 END),
                       AVG(COALESCE(payout_pct, 0))
                FROM trades
                WHERE result IN ('WIN','LOSS') AND payout_pct > 0
                GROUP BY symbol, side HAVING COUNT(*) >= ?
            """, (int(min_samples),)).fetchall()
            out = {}
            for sym, side, total, wins, avg_payout in rows:
                wr = wins / total
                ev = (wr * avg_payout / 100.0) - (1 - wr)
                out[(sym, side)] = {"win_rate": wr, "samples": total, "avg_payout": avg_payout, "ev_per_dollar": ev}
            return out
        return self._exec_retry(_op, "EV") or {}

    def equity_curve_append(self, balance, reason="", trade_id=None):
        def _op():
            self.conn.execute("INSERT INTO equity_curve(ts, balance, reason, trade_id) VALUES (?, ?, ?, ?)",
                              (time.time(), float(balance), reason, trade_id))
            self.conn.commit()
        self._exec_retry(_op, "EQUITY")

    def equity_curve_stats(self):
        def _op():
            rows = self.conn.execute("SELECT balance FROM equity_curve ORDER BY id").fetchall()
            if len(rows) < 2: return None
            balances = [float(r[0]) for r in rows]
            peak = balances[0]; max_dd = 0.0
            for b in balances:
                if b > peak: peak = b
                dd = (peak - b) / peak * 100 if peak else 0
                if dd > max_dd: max_dd = dd
            return {"max_drawdown_pct": max_dd, "current": balances[-1], "peak": peak}
        return self._exec_retry(_op, "EQUITY-STATS")
# ============================================================
# Part 2: Indicators, 8 Models, Ensemble, Calibration, MTF, Payout
# ============================================================

def format_display_time(ts_val: float) -> str:
    dt_local = datetime.fromtimestamp(ts_val, tz=TZ_DISPLAY)
    dt_utc = datetime.fromtimestamp(ts_val, tz=timezone.utc)
    return f"{dt_local.strftime('%H:%M:%S')} (UTC{DISPLAY_TZ_OFFSET_HOURS:+d} / {dt_utc.strftime('%H:%M:%S')} UTC)"

def ema(values: np.ndarray, period: int) -> np.ndarray:
    if values.size < period: return np.array([], dtype=np.float64)
    alpha = 2.0 / (period + 1.0)
    out = np.empty(values.size, dtype=np.float64)
    out[:period - 1] = np.nan
    out[period - 1] = float(np.mean(values[:period]))
    for i in range(period, values.size): out[i] = alpha * float(values[i]) + (1.0 - alpha) * out[i - 1]
    return out

def macd_series(closes: np.ndarray, fast=MACD_FAST, slow=MACD_SLOW, signal=MACD_SIGNAL):
    if closes.size < slow + signal: return None, None, None
    ema_fast = ema(closes, fast); ema_slow = ema(closes, slow)
    macd_line = ema_fast - ema_slow; valid_start = slow - 1
    signal_valid = ema(macd_line[valid_start:], signal)
    signal_line = np.full_like(macd_line, np.nan)
    if signal_valid.size > 0: signal_line[valid_start + signal - 1:] = signal_valid[signal - 1:]
    return macd_line, signal_line, macd_line - signal_line

def rsi_last(values: np.ndarray, period: int = 7):
    if values.size < period + 2: return None
    window_size = max(period * 3, period + 20)
    deltas = np.diff(values[-window_size:])
    if deltas.size == 0: return None
    gains = np.where(deltas > 0, deltas, 0.0); losses = np.where(deltas < 0, -deltas, 0.0)
    avg_gain = float(np.mean(gains[:period])); avg_loss = float(np.mean(losses[:period]))
    for i in range(period, len(deltas)):
        avg_gain = (avg_gain * (period - 1) + gains[i]) / period
        avg_loss = (avg_loss * (period - 1) + losses[i]) / period
    if avg_loss == 0: return 100.0
    return float(100.0 - (100.0 / (1.0 + (avg_gain / avg_loss))))

def bollinger_bands(values: np.ndarray, period: int = 20, num_std: float = 2.0):
    if values.size < period: return None, None, None
    window = values[-period:]; mid = float(np.mean(window)); std = float(np.std(window))
    return mid + num_std * std, mid, mid - num_std * std

def stochastic_kd(highs: np.ndarray, lows: np.ndarray, closes: np.ndarray, k_period: int = 5, d_period: int = 3):
    if closes.size < k_period + d_period: return None, None
    k_vals = []
    for i in range(0, k_period + d_period - 1):
        idx_end = closes.size - i
        idx_start = max(0, idx_end - k_period)
        if idx_end <= 0: continue
        h_max = float(np.max(highs[idx_start:idx_end])); l_min = float(np.min(lows[idx_start:idx_end]))
        c_now = float(closes[idx_end - 1])
        k_vals.append(((c_now - l_min) / max(h_max - l_min, 1e-9)) * 100.0)
    if not k_vals: return None, None
    k_arr = np.array(k_vals, dtype=np.float64)
    return float(k_arr[-1]), float(np.mean(k_arr[-min(d_period, len(k_arr)):]))

def calc_atr(highs: np.ndarray, lows: np.ndarray, closes: np.ndarray, period: int = 10) -> float:
    if closes.size < period + 1: return 0.00015
    tr_list = [max(float(highs[i]) - float(lows[i]), abs(float(highs[i]) - float(closes[i - 1])),
                   abs(float(lows[i]) - float(closes[i - 1]))) for i in range(-period, 0)]
    return float(np.mean(tr_list)) if tr_list else 0.00015

def is_spike_candle(opens: np.ndarray, highs: np.ndarray, lows: np.ndarray, closes: np.ndarray, atr: float) -> bool:
    if closes.size < 2 or atr <= 0: return False
    rng = float(highs[-1]) - float(lows[-1]); body = abs(float(closes[-1]) - float(opens[-1]))
    return rng > atr * 2.8 and body < rng * 0.35

def detect_market_regime(closes: np.ndarray, highs: np.ndarray, lows: np.ndarray) -> str:
    if closes.size < 50: return "RANGE"
    ema50 = ema(closes, 50)
    if ema50.size < 6 or np.isnan(ema50[-1]) or np.isnan(ema50[-6]): return "RANGE"
    atr = calc_atr(highs, lows, closes, 14); slope = abs(float(ema50[-1]) - float(ema50[-6]))
    return "TREND" if slope >= max(atr * 1.1, 0.00018) else "RANGE"

def detect_candle_patterns(opens, highs, lows, closes):
    out = []; n = len(closes)
    if n < 3 or len(opens) < n or len(highs) < n or len(lows) < n: return out
    def _body(i): return float(closes[i]) - float(opens[i])
    def _range(i): return max(float(highs[i]) - float(lows[i]), 1e-9)
    def _upper_wick(i): return float(highs[i]) - max(float(opens[i]), float(closes[i]))
    def _lower_wick(i): return min(float(opens[i]), float(closes[i])) - float(lows[i])
    def _is_bull(i): return closes[i] > opens[i]
    def _is_bear(i): return closes[i] < opens[i]
    def _is_marubozu(i, threshold=0.1): return abs(_body(i)) / _range(i) >= (1.0 - threshold)
    c1, c2 = n - 2, n - 1; b1, b2 = abs(_body(c1)), abs(_body(c2))
    if _is_bear(c1) and _is_bull(c2) and b2 > b1 * 1.15 and opens[c2] <= closes[c1] and closes[c2] >= opens[c1]:
        out.append({"name": "Bullish Engulfing", "side": "CALL", "strength": 82.0})
    if _is_bull(c1) and _is_bear(c2) and b2 > b1 * 1.15 and opens[c2] >= closes[c1] and closes[c2] <= opens[c1]:
        out.append({"name": "Bearish Engulfing", "side": "PUT", "strength": 82.0})
    rng = _range(c2); body = abs(_body(c2)); uw = _upper_wick(c2); lw = _lower_wick(c2)
    if lw >= body * 2.1 and uw <= body * 0.45 and _is_bull(c2): out.append({"name": "Hammer", "side": "CALL", "strength": 72.0})
    if uw >= body * 2.1 and lw <= body * 0.45 and _is_bear(c2): out.append({"name": "Shooting Star", "side": "PUT", "strength": 72.0})
    if max(uw, lw) >= rng * 0.65 and body <= rng * 0.25:
        if lw > uw: out.append({"name": "Bullish Pin Bar", "side": "CALL", "strength": 74.0})
        elif uw > lw: out.append({"name": "Bearish Pin Bar", "side": "PUT", "strength": 74.0})
    if n >= 3:
        c0 = n - 3
        if _is_bear(c0) and abs(_body(c1)) < abs(_body(c0)) * 0.45 and _is_bull(c2) and closes[c2] > (opens[c0] + closes[c0]) / 2:
            out.append({"name": "Morning Star", "side": "CALL", "strength": 86.0})
        if _is_bull(c0) and abs(_body(c1)) < abs(_body(c0)) * 0.45 and _is_bear(c2) and closes[c2] < (opens[c0] + closes[c0]) / 2:
            out.append({"name": "Evening Star", "side": "PUT", "strength": 86.0})
        if _is_bull(c0) and _is_bull(c1) and _is_bull(c2) and closes[c1] > closes[c0] and closes[c2] > closes[c1]:
            out.append({"name": "Three White Soldiers", "side": "CALL", "strength": 78.0})
        if _is_bear(c0) and _is_bear(c1) and _is_bear(c2) and closes[c1] < closes[c0] and closes[c2] < closes[c1]:
            out.append({"name": "Three Black Crows", "side": "PUT", "strength": 78.0})
    tol = max(_range(c1), _range(c2)) * 0.10
    if abs(highs[c1] - highs[c2]) <= tol and _is_bull(c1) and _is_bear(c2):
        out.append({"name": "Tweezer Top", "side": "PUT", "strength": 66.0})
    if abs(lows[c1] - lows[c2]) <= tol and _is_bear(c1) and _is_bull(c2):
        out.append({"name": "Tweezer Bottom", "side": "CALL", "strength": 66.0})
    if _is_marubozu(c2):
        out.append({"name": "Bullish Marubozu" if _is_bull(c2) else "Bearish Marubozu",
                    "side": "CALL" if _is_bull(c2) else "PUT", "strength": 70.0})
    return out

def compute_pattern_score(patterns, closes, opens, highs, lows):
    if not patterns: return 0.0
    score = 0.0
    for p in patterns[-3:]:
        s = float(p.get("strength", 0.0))
        if s < 65.0: continue
        if p.get("side") == "CALL": score += s
        elif p.get("side") == "PUT": score -= s
    return max(-100.0, min(100.0, score))

# ================== الكاليبريشن الذكي ==================
FUTURE_CAL = None
def _fc_clamp(v, lo, hi): return max(lo, min(hi, float(v)))

class FutureCalibration:
    def __init__(self, path=FUTURE_CALIBRATION_FILE):
        self.path = path; self.records = []; self._load()

    def _load(self):
        if os.path.exists(self.path):
            try:
                with open(self.path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                    if isinstance(data, list): self.records = data
                    elif isinstance(data, dict) and isinstance(data.get("records"), list): self.records = data["records"]
            except Exception as exc: print(f"[FC-CAL-LOAD-ERR] {exc}")

    def _save(self):
        try:
            with open(self.path, "w", encoding="utf-8") as f:
                json.dump({"records": self.records[-2000:]}, f, ensure_ascii=False)
        except Exception as exc: print(f"[FC-CAL-SAVE-ERR] {exc}")

    def record(self, predicted_side, actual_side, confidence, regime=None, hour=None, dow=None):
        self.records.append({
            "pred": predicted_side, "actual": actual_side, "conf": round(float(confidence), 1),
            "ts": time.time(), "regime": regime, "hour": hour, "dow": dow,
        })
        if len(self.records) > 2000: self.records = self.records[-2000:]
        self._save()

    def _select(self, regime=None, hour=None, dow=None):
        recs = [r for r in self.records if r.get("actual") in ("CALL", "PUT")]
        if CALIBRATION_BY_REGIME and regime:
            sub = [r for r in recs if r.get("regime") == regime]
            if len(sub) >= 12: recs = sub
        if CALIBRATION_BY_HOUR and hour is not None:
            sub = [r for r in recs if r.get("hour") == hour]
            if len(sub) >= 12: recs = sub
        if CALIBRATION_BY_DOW and dow is not None:
            sub = [r for r in recs if r.get("dow") == dow]
            if len(sub) >= 15: recs = sub
        return recs

    def rolling_accuracy(self, window=FUTURE_CALIBRATION_WINDOW, regime=None, hour=None, dow=None):
        recs = self._select(regime, hour, dow)[-window:]
        recs = [r for r in recs if r.get("actual") in ("CALL", "PUT")]
        if not recs: return None
        correct = sum(1 for r in recs if r.get("pred") == r.get("actual"))
        return correct / len(recs)

    def adaptive_threshold(self, regime=None, hour=None, dow=None):
        acc = self.rolling_accuracy(regime=regime, hour=hour, dow=dow); base = FUTURE_MIN_CONFIDENCE
        if acc is None: return base
        if acc <= 0.45: return FUTURE_ADAPTIVE_CEIL
        if acc >= 0.70: return FUTURE_ADAPTIVE_FLOOR
        t = (acc - 0.45) / 0.25
        return _fc_clamp(FUTURE_ADAPTIVE_CEIL - t * (FUTURE_ADAPTIVE_CEIL - FUTURE_ADAPTIVE_FLOOR), FUTURE_ADAPTIVE_FLOOR, FUTURE_ADAPTIVE_CEIL)

    def calibrate_confidence(self, raw_conf, regime=None, hour=None, dow=None):
        recs = self._select(regime, hour, dow)
        if len(recs) < 15: return raw_conf
        lo = max(0, int(raw_conf // 10) * 10); hi = lo + 10
        bucket = [r for r in recs if (lo <= float(r.get("conf", 0)) < hi) or (lo == 100 and float(r.get("conf", 0)) >= 100)]
        decided = [r for r in bucket if r.get("actual") in ("CALL", "PUT")]
        if len(decided) < 8: return raw_conf
        wr = sum(1 for r in decided if r.get("pred") == r.get("actual")) / len(decided) * 100.0
        return _fc_clamp(0.5 * raw_conf + 0.5 * wr, 0.0, 100.0)

    def calibration_curve(self, window=200):
        recs = [r for r in self.records[-window:] if r.get("actual") in ("CALL", "PUT")]
        buckets = {}
        for r in recs:
            b = (int(float(r.get("conf", 0)) // 10) * 10)
            if b not in buckets: buckets[b] = {"w": 0, "l": 0}
            if r.get("pred") == r.get("actual"): buckets[b]["w"] += 1
            else: buckets[b]["l"] += 1
        return {b: {"wr": d["w"] / (d["w"] + d["l"]) * 100 if (d["w"] + d["l"]) else 0,
                    "samples": d["w"] + d["l"], "expected": b + 5,
                    "delta": (d["w"] / (d["w"] + d["l"]) * 100 - (b + 5)) if (d["w"] + d["l"]) else 0}
                for b, d in buckets.items()}

def get_future_cal():
    global FUTURE_CAL
    if FUTURE_CAL is None: FUTURE_CAL = FutureCalibration()
    return FUTURE_CAL

# ================== الأوزان الأونلاين ==================
def _default_weights():
    return {"trend": 1.4, "meanrev": 1.0, "volrange": 1.0, "pattern": 0.9, "stoch": 0.7,
            "microflow": 1.1, "analog": 1.6, "microstruct": 1.5}

def get_online_weights():
    w = _default_weights()
    if not ONLINE_WEIGHTS_ENABLED: return w
    if os.path.exists(ONLINE_WEIGHTS_FILE):
        try:
            with open(ONLINE_WEIGHTS_FILE, "r", encoding="utf-8") as f: data = json.load(f)
            if isinstance(data, dict):
                for k in w:
                    if k in data and isinstance(data[k], (int, float)):
                        w[k] = max(WEIGHT_MIN, min(WEIGHT_MAX, float(data[k])))
        except Exception as exc: print(f"[OW-LOAD-ERR] {exc}")
    return w

def save_online_weights(w):
    try:
        with open(ONLINE_WEIGHTS_FILE, "w", encoding="utf-8") as f: json.dump(w, f, ensure_ascii=False)
    except Exception as exc: print(f"[OW-SAVE-ERR] {exc}")

def update_online_weights(model_votes, actual_side):
    if not ONLINE_WEIGHTS_ENABLED or not model_votes or actual_side not in ("CALL", "PUT"): return
    acc = CandleStore().future_accuracy(window=1000)
    if acc.get("samples", 0) < ONLINE_WEIGHTS_MIN_TRADES:
        return
    default_w = _default_weights(); w = get_online_weights(); changed = False
    for name, v in model_votes.items():
        if name not in w or name == "microstruct": continue
        side = v.get("side"); conf = float(v.get("confidence", 0.0)) / 100.0
        if side in ("CALL", "PUT"):
            if side == actual_side: w[name] *= (1.0 + WEIGHT_LR * max(conf, 0.2))
            else: w[name] *= (1.0 - WEIGHT_LR * max(conf, 0.2))
            w[name] = 0.98 * max(WEIGHT_MIN, min(WEIGHT_MAX, w[name])) + 0.02 * default_w.get(name, 1.0)
            changed = True
    if changed: save_online_weights(w)

# ================== مخزن التكات + نموذج الميكرو-ستراكتشر ==================
TICK_BUFFERS = {}

def push_tick_buffer(symbol, ts, price):
    buf = TICK_BUFFERS.get(symbol)
    if buf is None:
        buf = deque(maxlen=400); TICK_BUFFERS[symbol] = buf
    buf.append((float(ts), float(price)))

def _fc_model_microstruct(opens, highs, lows, closes, symbol=None):
    buf = TICK_BUFFERS.get(symbol) if symbol else None
    if not buf or len(buf) < 20: return "NEUTRAL", 25.0, "no_ticks"
    now_ts = buf[-1][0]
    recent = [(t, p) for (t, p) in buf if now_ts - t <= 30.0]
    if len(recent) < 15: return "NEUTRAL", 25.0, "few_ticks"
    ts0, p0 = recent[0]; ts1, p1 = recent[-1]
    elapsed = max(ts1 - ts0, 0.5)
    vel = (p1 - p0) / elapsed
    mid = len(recent) // 2
    accel = 0.0
    if mid >= 2:
        t_m, p_m = recent[mid]
        v1 = (p_m - p0) / max(t_m - ts0, 0.5)
        v2 = (p1 - p_m) / max(ts1 - t_m, 0.5)
        accel = v2 - v1
    ups = sum(1 for i in range(1, len(recent)) if recent[i][1] > recent[i-1][1])
    downs = sum(1 for i in range(1, len(recent)) if recent[i][1] < recent[i-1][1])
    frac = (ups - downs) / max(ups + downs, 1)
    atr = calc_atr(highs, lows, closes, 10)
    if atr <= 0: atr = 0.00015
    hi20 = float(np.max(highs[-20:-1])) if highs.size >= 21 else float(np.max(highs))
    lo20 = float(np.min(lows[-20:-1])) if lows.size >= 21 else float(np.min(lows))
    c_last = float(closes[-1]); sweep = 0
    if c_last > hi20 and p1 < hi20: sweep = -1
    elif c_last < lo20 and p1 > lo20: sweep = 1
    prices = np.array([p for _, p in recent], dtype=np.float64)
    lo, hi = float(prices.min()), float(prices.max())
    pos_score = 0.0; poc_note = "flat"
    if hi - lo >= atr * 0.15:
        nb = 12; bins = np.linspace(lo, hi, nb + 1)
        hist, _ = np.histogram(prices, bins=bins)
        order = np.argsort(hist)[::-1]; total = int(hist.sum()); cum = 0; va_idx = []
        for idx in order:
            va_idx.append(int(idx)); cum += int(hist[idx])
            if total > 0 and cum / total >= 0.70: break
        vah = bins[max(va_idx) + 1]; val = bins[min(va_idx)]
        if p1 > vah: pos_score = 1.0; poc_note = f"above_VA({vah:.5f})"
        elif p1 < val: pos_score = -1.0; poc_note = f"below_VA({val:.5f})"
        else: pos_score = 0.0; poc_note = "in_VA"
    score = 0.0
    score += _fc_clamp(frac * 45.0, -45, 45)
    if vel > 0: score += 20.0
    elif vel < 0: score -= 20.0
    if accel > 0: score += 10.0
    elif accel < 0: score -= 10.0
    score += pos_score * 20.0
    score += sweep * 35.0
    if closes.size >= 3:
        if lows[-1] > highs[-3]: score += 15.0
        elif highs[-1] < lows[-3]: score -= 15.0
    side = "CALL" if score > 0 else ("PUT" if score < 0 else "NEUTRAL")
    conf = _fc_clamp(35.0 + abs(score) * 0.60, 0.0, 100.0)
    return side, conf, f"vel={vel:.5f},fr={frac:.2f},{poc_note},sw={sweep}"

# ================== النماذج الثمانية ==================
def _fc_model_trend(opens, highs, lows, closes):
    if closes.size < 55: return "NEUTRAL", 30.0, "insufficient"
    ema_f = ema(closes, 8); ema_s = ema(closes, 21); ema_50 = ema(closes, 50)
    if ema_f.size == 0 or ema_s.size == 0 or ema_50.size == 0: return "NEUTRAL", 30.0, "ema_unavailable"
    f_last = float(ema_f[-1]); s_last = float(ema_s[-1]); f_prev = float(ema_f[-2]) if ema_f.size >= 2 else f_last
    c_last = float(closes[-1])
    macd_l, sig_l, hist = macd_series(closes, 8, 21, 9)
    h_last = float(hist[-1]) if hist is not None and hist.size and not np.isnan(hist[-1]) else 0.0
    h_prev = float(hist[-2]) if hist is not None and hist.size >= 2 and not np.isnan(hist[-2]) else h_last
    h_accel = h_last - h_prev; score = 0.0
    if f_last > s_last: score += 35.0
    elif f_last < s_last: score -= 35.0
    if c_last > float(ema_50[-1]): score += 15.0
    elif c_last < float(ema_50[-1]): score -= 15.0
    if macd_l is not None and macd_l.size:
        m_last = float(macd_l[-1]); s_last2 = float(sig_l[-1]) if sig_l is not None and sig_l.size else 0.0
        if m_last > s_last2: score += 20.0
        elif m_last < s_last2: score -= 20.0
    score += _fc_clamp(h_accel * 1e4, -20.0, 20.0)
    if f_last > f_prev: score += 10.0
    elif f_last < f_prev: score -= 10.0
    if hist is not None and hist.size >= 3:
        if hist[-1] > 0 and hist[-2] > 0 and hist[-3] > 0: score += 10.0
        elif hist[-1] < 0 and hist[-2] < 0 and hist[-3] < 0: score -= 10.0
    side = "CALL" if score > 0 else ("PUT" if score < 0 else "NEUTRAL")
    return side, _fc_clamp(40.0 + abs(score) * 0.75, 0.0, 100.0), f"score={score:.1f}"

def _fc_model_meanrev(opens, highs, lows, closes):
    if closes.size < 25: return "NEUTRAL", 30.0, "insufficient"
    c_last = float(closes[-1]); up, mid, low = bollinger_bands(closes, 20, 2.0); rsi_v = rsi_last(closes, 7)
    if up is None or low is None or rsi_v is None: return "NEUTRAL", 30.0, "ind_unavailable"
    width = max(up - low, 1e-9); pos = (c_last - low) / width; score = 0.0
    if pos <= 0.05: score += 45.0
    elif pos <= 0.20: score += 25.0
    elif pos >= 0.95: score -= 45.0
    elif pos >= 0.80: score -= 25.0
    if rsi_v <= 25: score += 30.0
    elif rsi_v <= 35: score += 15.0
    elif rsi_v >= 75: score -= 30.0
    elif rsi_v >= 65: score -= 15.0
    if c_last <= low * 1.0002: score += 15.0
    elif c_last >= up * 0.9998: score -= 15.0
    side = "CALL" if score > 0 else ("PUT" if score < 0 else "NEUTRAL")
    return side, _fc_clamp(35.0 + abs(score) * 0.70, 0.0, 100.0), f"pos={pos:.2f},rsi={rsi_v:.1f}"

def _fc_model_volrange(opens, highs, lows, closes):
    if closes.size < 30: return "NEUTRAL", 30.0, "insufficient"
    atr = calc_atr(highs, lows, closes, 10)
    if atr <= 0: return "NEUTRAL", 30.0, "atr_zero"
    bodies = closes[-5:] - opens[-5:]; avg_body = float(np.mean(bodies)) if bodies.size else 0.0
    recent_hi = float(np.max(highs[-20:-1])) if highs.size >= 21 else float(np.max(highs))
    recent_lo = float(np.min(lows[-20:-1])) if lows.size >= 21 else float(np.min(lows))
    mid = (recent_hi + recent_lo) / 2.0; c_last = float(closes[-1]); score = 0.0
    if avg_body > 0: score += 25.0
    elif avg_body < 0: score -= 25.0
    if c_last > mid: score += 15.0
    elif c_last < mid: score -= 15.0
    prev_rng = float(np.mean(highs[-6:-1] - lows[-6:-1])) if highs.size >= 6 else 0.0
    cur_rng = float(highs[-1] - lows[-1])
    if prev_rng > 0:
        if cur_rng > prev_rng * 1.4: score += 20.0 if c_last > mid else -20.0
        elif cur_rng < prev_rng * 0.6: score -= 10.0 if c_last > mid else -10.0
    side = "CALL" if score > 0 else ("PUT" if score < 0 else "NEUTRAL")
    return side, _fc_clamp(35.0 + abs(score) * 0.65, 0.0, 100.0), f"body={avg_body:.5f}"

def _fc_model_pattern(opens, highs, lows, closes):
    if closes.size < 3: return "NEUTRAL", 20.0, "insufficient"
    pats = detect_candle_patterns(opens, highs, lows, closes) if PATTERN_ENABLED else []
    if not pats: return "NEUTRAL", 25.0, "none"
    ps = compute_pattern_score(pats, closes, opens, highs, lows)
    side = "CALL" if ps > 0 else ("PUT" if ps < 0 else "NEUTRAL")
    top = pats[-1].get("name", "?") if pats else "?"
    return side, _fc_clamp(30.0 + abs(ps) * 0.60, 0.0, 100.0), f"{top},ps={ps:.0f}"

def _fc_model_stoch(opens, highs, lows, closes):
    if closes.size < 10: return "NEUTRAL", 30.0, "insufficient"
    k, d = stochastic_kd(highs, lows, closes, 5, 3)
    if k is None or d is None: return "NEUTRAL", 30.0, "ind_unavailable"
    score = 0.0
    if k < 20 and k > d: score += 40.0
    elif k < 20: score += 15.0
    elif k > 80 and k < d: score -= 40.0
    elif k > 80: score -= 15.0
    if k > d and 30 < k < 70: score += 15.0
    elif k < d and 30 < k < 70: score -= 15.0
    side = "CALL" if score > 0 else ("PUT" if score < 0 else "NEUTRAL")
    return side, _fc_clamp(35.0 + abs(score) * 0.65, 0.0, 100.0), f"k={k:.1f},d={d:.1f}"

def _fc_model_microflow(opens, highs, lows, closes):
    n = closes.size
    if n < 10: return "NEUTRAL", 30.0, "insufficient"
    diffs = np.diff(closes[-13:]) if n >= 13 else np.diff(closes)
    if diffs.size == 0: return "NEUTRAL", 30.0, "insufficient"
    ups = int(np.sum(diffs > 0)); downs = int(np.sum(diffs < 0)); flats = diffs.size - ups - downs
    score = ((ups - downs) / max(diffs.size, 1)) * 60.0
    if n >= 4:
        bsum = float(np.sum(closes[-3:] - opens[-3:]))
        if bsum > 0: score += 12.0
        elif bsum < 0: score -= 12.0
    side = "CALL" if score > 0 else ("PUT" if score < 0 else "NEUTRAL")
    return side, _fc_clamp(35.0 + abs(score) * 0.70, 0.0, 100.0), f"up={ups}/dn={downs}/fl={flats}"

def _fc_model_analog(opens, highs, lows, closes):
    n = closes.size; W = FUTURE_ANALOG_WINDOW
    if n < W + FUTURE_MIN_ANALOG_SAMPLES + 2: return "NEUTRAL", 25.0, "insufficient"
    cur = closes[-W:]; cur_n = (cur - cur.mean()) / max(cur.std(), 1e-9)
    lookback = max(0, n - 2 * W)
    if lookback < FUTURE_MIN_ANALOG_SAMPLES: return "NEUTRAL", 25.0, "short_lookback"
    candidates = []
    for i in range(0, lookback):
        win = closes[i:i + W]
        if win.size < W: continue
        wn = (win - win.mean()) / max(win.std(), 1e-9)
        dist = float(np.sum((wn - cur_n) ** 2))
        if not np.isfinite(dist): continue
        nxt_idx = i + W
        if nxt_idx >= n: continue
        nxt_close = float(closes[nxt_idx]); cur_close_hist = float(closes[nxt_idx - 1])
        outcome = 1 if nxt_close > cur_close_hist else (-1 if nxt_close < cur_close_hist else 0)
        candidates.append((dist, outcome))
    if len(candidates) < FUTURE_MIN_ANALOG_SAMPLES: return "NEUTRAL", 25.0, f"cands={len(candidates)}"
    candidates.sort(key=lambda x: x[0])
    k = min(FUTURE_ANALOG_K, len(candidates)); top = candidates[:k]
    weights = [1.0 / (d + 1e-6) for d, _ in top]; wsum = sum(weights)
    if wsum <= 0: return "NEUTRAL", 25.0, "wsum_zero"
    vote = sum(w * o for (_, o), w in zip(top, weights)) / wsum
    side = "CALL" if vote > 0 else ("PUT" if vote < 0 else "NEUTRAL")
    if side == "CALL": hits = sum(1 for _, o in top if o > 0)
    elif side == "PUT": hits = sum(1 for _, o in top if o < 0)
    else: hits = 0
    return side, _fc_clamp(35.0 + abs(vote) * 50.0, 0.0, 100.0), f"vote={vote:.2f},hit={hits / max(k, 1):.2f},k={k}"

# ================== Ensemble مع regime-aware weights ==================
def _fc_ensemble(opens, highs, lows, closes, symbol=None, disabled_models=None, use_online=True):
    disabled = set(disabled_models or [])
    regime = detect_market_regime(closes, highs, lows)
    regime_mult = {
        "TREND": {"trend": 1.5, "volrange": 1.0, "microflow": 1.3, "meanrev": 0.4, "stoch": 0.5, "analog": 1.0, "pattern": 0.9},
        "RANGE": {"meanrev": 1.4, "stoch": 1.2, "pattern": 1.2, "analog": 1.2, "trend": 0.5, "volrange": 0.5, "microflow": 0.6},
    }
    mult = regime_mult.get(regime, {})
    static = [
        ("trend", _fc_model_trend, 1.4), ("meanrev", _fc_model_meanrev, 1.0),
        ("volrange", _fc_model_volrange, 1.0), ("pattern", _fc_model_pattern, 0.9),
        ("stoch", _fc_model_stoch, 0.7), ("microflow", _fc_model_microflow, 1.1),
        ("analog", _fc_model_analog, 1.6), ("microstruct", _fc_model_microstruct, 1.5),
    ]
    wmap = get_online_weights() if use_online else _default_weights()
    votes = {}; call_w = 0.0; put_w = 0.0
    for name, fn, w_static in static:
        if name in disabled: continue
        weight = float(wmap.get(name, w_static)) * mult.get(name, 1.0)
        try:
            if name == "microstruct": side, conf, note = fn(opens, highs, lows, closes, symbol)
            else: side, conf, note = fn(opens, highs, lows, closes)
        except Exception as exc: side, conf, note = "NEUTRAL", 25.0, f"err:{type(exc).__name__}"
        votes[name] = {"side": side, "confidence": round(float(conf), 1), "note": note, "weight": round(weight, 3)}
        if side == "CALL": call_w += weight * (conf / 100.0)
        elif side == "PUT": put_w += weight * (conf / 100.0)
    total = call_w + put_w
    if total <= 0: return "NEUTRAL", 0.0, 0, votes
    winner_share = max(call_w, put_w) / total
    direction = "CALL" if call_w >= put_w else "PUT"
    confidence = _fc_clamp(50.0 + (winner_share - 0.5) * 150.0, 0.0, 100.0)
    active_models = sum(1 for v in votes.values() if v.get("side") in ("CALL", "PUT"))
    agreement = 0
    for v in votes.values():
        v_side = v.get("side")
        v_conf = float(v.get("confidence", 0.0))
        v_note = str(v.get("note", "")).lower()
        if v_side not in ("CALL", "PUT"): continue
        if v_conf < 55.0: continue
        if "no_ticks" in v_note or "insufficient" in v_note: continue
        if v_side == direction: agreement += 1
    if active_models > 0 and agreement < max(2, int(active_models * 0.5)):
        confidence = _fc_clamp(confidence * 0.85, 0.0, 100.0)
    return direction, confidence, agreement, votes

# ================== MTF (مع cache) ==================
_MTF_CACHE = {}
_MTF_CACHE_TTL = 60.0

def compute_mtf_info(symbol, direction):
    cache_key = (symbol, direction)
    now = time.time()
    cached = _MTF_CACHE.get(cache_key)
    if cached and (now - cached["ts"]) < _MTF_CACHE_TTL:
        return cached["data"]
    info = {"enabled": MTF_ENABLED, "tfs": {}, "conflict": False, "agree": 0, "oppose": 0}
    if not MTF_ENABLED or not symbol or direction == "NEUTRAL": return info
    store = CandleStore()
    for tf in MTF_TFS:
        o, h_, l, c = store.load_full_ohlc(symbol, 180, period=tf)
        if c.size < 60: info["tfs"][tf] = "no_data"; continue
        ema_f = ema(c, 8); ema_s = ema(c, 21); ema_50 = ema(c, 50)
        if ema_f.size == 0 or ema_s.size == 0 or ema_50.size == 0: info["tfs"][tf] = "no_data"; continue
        m_line, s_line, hist = macd_series(c, 8, 21, 9)
        h_last = float(hist[-1]) if hist is not None and hist.size and not np.isnan(hist[-1]) else 0.0
        bias = 0
        if float(ema_f[-1]) > float(ema_s[-1]) and float(c[-1]) > float(ema_50[-1]) and h_last > 0: bias = 1
        elif float(ema_f[-1]) < float(ema_s[-1]) and float(c[-1]) < float(ema_50[-1]) and h_last < 0: bias = -1
        info["tfs"][tf] = "CALL" if bias > 0 else ("PUT" if bias < 0 else "NEUTRAL")
        if direction == "CALL":
            if bias > 0: info["agree"] += 1
            elif bias < 0: info["oppose"] += 1
        else:
            if bias < 0: info["agree"] += 1
            elif bias > 0: info["oppose"] += 1
    if info["oppose"] > 0: info["conflict"] = True
    _MTF_CACHE[cache_key] = {"ts": now, "data": info}
    return info

# ================== Payout ==================
ASSET_PAYOUTS = {}
def _load_asset_payouts():
    global ASSET_PAYOUTS
    if os.path.exists(ASSET_PAYOUT_FILE):
        try:
            with open(ASSET_PAYOUT_FILE, "r", encoding="utf-8") as f: data = json.load(f)
            if isinstance(data, dict): ASSET_PAYOUTS = data
        except Exception as exc: print(f"[PAY-LOAD-ERR] {exc}")
def _save_asset_payouts():
    try:
        with open(ASSET_PAYOUT_FILE, "w", encoding="utf-8") as f: json.dump(ASSET_PAYOUTS, f, ensure_ascii=False)
    except Exception as exc: print(f"[PAY-SAVE-ERR] {exc}")
def record_asset_payout(symbol, payout_pct):
    if not symbol or not isinstance(payout_pct, (int, float)): return
    try:
        ASSET_PAYOUTS[str(symbol).strip()] = {"payout": float(payout_pct), "ts": time.time()}; _save_asset_payouts()
    except Exception as exc: print(f"[PAY-REC-ERR] {exc}")
def get_asset_payout(symbol):
    rec = ASSET_PAYOUTS.get(symbol)
    if isinstance(rec, dict): return float(rec.get("payout", PAYOUT_PCT))
    return None
def pick_best_payout_symbol(exclude=None):
    best = None; bestp = -1.0
    for s in SYMBOLS:
        if exclude and s == exclude: continue
        p = get_asset_payout(s)
        if isinstance(p, (int, float)) and p > bestp: bestp = float(p); best = s
    if best and bestp >= AUTO_SWITCH_MIN_PAYOUT: return best, bestp
    return None, None
_load_asset_payouts()

# ================== Account Guard ==================
ACCOUNT_GUARD = {"date": None, "day_start_balance": None, "profit_locked": False, "locked_at": None, "locked_balance": None}
def _load_account_guard():
    global ACCOUNT_GUARD
    if os.path.exists(ACCOUNT_GUARD_FILE):
        try:
            with open(ACCOUNT_GUARD_FILE, "r", encoding="utf-8") as f: data = json.load(f)
            if isinstance(data, dict): ACCOUNT_GUARD.update(data)
        except Exception as exc: print(f"[AG-LOAD-ERR] {exc}")
def _save_account_guard():
    try:
        with open(ACCOUNT_GUARD_FILE, "w", encoding="utf-8") as f: json.dump(ACCOUNT_GUARD, f, ensure_ascii=False)
    except Exception as exc: print(f"[AG-SAVE-ERR] {exc}")
_load_account_guard()
def ensure_day_baseline(balance):
    today = datetime.now(TZ_DISPLAY).strftime("%Y-%m-%d")
    if ACCOUNT_GUARD.get("date") != today:
        ACCOUNT_GUARD["date"] = today
        ACCOUNT_GUARD["day_start_balance"] = float(balance) if isinstance(balance, (int, float)) else None
        _save_account_guard()
    elif ACCOUNT_GUARD.get("day_start_balance") is None and isinstance(balance, (int, float)):
        ACCOUNT_GUARD["day_start_balance"] = float(balance); _save_account_guard()
def check_profit_lock(balance):
    if not PROFIT_LOCK_ENABLED or ACCOUNT_GUARD.get("profit_locked"): return False, None, None
    if not isinstance(balance, (int, float)): return False, None, None
    ensure_day_baseline(balance)
    base = ACCOUNT_GUARD.get("day_start_balance")
    if not isinstance(base, (int, float)) or base <= 0: return False, None, None
    profit = float(balance) - float(base); reason = None
    if PROFIT_TARGET_USD > 0 and profit >= PROFIT_TARGET_USD:
        reason = f"profit_target_usd(+${profit:.2f} >= ${PROFIT_TARGET_USD:.2f})"
    elif PROFIT_TARGET_PCT > 0 and (profit / base * 100.0) >= PROFIT_TARGET_PCT:
        reason = f"profit_target_pct(+{profit / base * 100.0:.2f}% >= {PROFIT_TARGET_PCT:.2f}%)"
    elif DAILY_LOSS_LIMIT_PCT > 0 and (profit / base * 100.0) <= -abs(DAILY_LOSS_LIMIT_PCT):
        reason = f"daily_loss_limit({profit / base * 100.0:.2f}% <= -{abs(DAILY_LOSS_LIMIT_PCT):.2f}%)"
    if reason:
        ACCOUNT_GUARD["profit_locked"] = True; ACCOUNT_GUARD["locked_at"] = time.time()
        ACCOUNT_GUARD["locked_balance"] = float(balance); _save_account_guard()
        msg = (f"🔒 <b>تم قفل الحساب — حماية الأرباح</b>\n◈ <b>السبب:</b> <code>{h(reason)}</code>\n"
               f"◈ <b>الرصيد:</b> <code>${float(balance):,.2f}</code>\n◈ <b>بداية اليوم:</b> <code>${float(base):,.2f}</code>\n"
               f"◈ 💡 اسحب أرباحك من المنصة يدوياً، ثم استخدم <code>/reset_lock</code> لفتح التداول.")
        return True, reason, msg
    return False, None, None
def reset_account_guard(current_balance=None):
    ACCOUNT_GUARD["profit_locked"] = False; ACCOUNT_GUARD["locked_at"] = None; ACCOUNT_GUARD["locked_balance"] = None
    ACCOUNT_GUARD["date"] = datetime.now(TZ_DISPLAY).strftime("%Y-%m-%d")
    if isinstance(current_balance, (int, float)): ACCOUNT_GUARD["day_start_balance"] = float(current_balance)
    _save_account_guard()
def is_account_locked():
    if not (PROFIT_LOCK_ENABLED and ACCOUNT_GUARD.get("profit_locked")): return False
    locked_at = ACCOUNT_GUARD.get("locked_at")
    if locked_at and datetime.fromtimestamp(locked_at, tz=TZ_DISPLAY).date() != datetime.now(TZ_DISPLAY).date():
        reset_account_guard(STATE.account_balance)  # يوم جديد: فك القفل
        return False
    return True

# ================== EV ==================
def compute_ev_gate(symbol=None, strategy=None):
    if not EV_GATE_ENABLED: return {"enabled": False, "ok": True, "reason": None}
    payout = get_asset_payout(symbol) if symbol else None
    if payout is None: payout = PAYOUT_PCT
    breakeven = 100.0 / (1.0 + payout / 100.0); threshold = breakeven + EV_MARGIN_PCT
    if strategy is None:
        try: strategy = STATE.strategy
        except Exception: strategy = "multi"
    rows = CandleStore().recent_trade_results(EV_WINDOW, strategy=strategy)
    decided = [r for r in rows if r in ("WIN", "LOSS")]
    if len(decided) < EV_MIN_SAMPLES:
        return {"enabled": True, "ok": True, "samples": len(decided), "threshold": round(threshold, 1),
                "payout": payout, "winrate": None, "reason": "warmup"}
    wr = sum(1 for r in decided if r == "WIN") / len(decided) * 100.0
    ok = wr >= threshold
    return {"enabled": True, "ok": ok, "samples": len(decided), "threshold": round(threshold, 1),
            "payout": payout, "winrate": round(wr, 1),
            "reason": None if ok else f"ev_gate_low_winrate({wr:.1f}%<{threshold:.1f}%)"}

# ================== Guard ==================
def compute_guard_info(symbol, closes, highs, lows):
    info = {"enabled": GUARD_ENABLED, "ok": True, "reasons": []}
    if not GUARD_ENABLED: return info
    try: tick = STATE.last_ticks_by_symbol.get(symbol)
    except Exception: tick = None
    if tick is not None:
        age = None
        try:
            ts_val = float(tick.ts)
            if ts_val > 1e12: ts_val /= 1000.0
            age = max(0.0, time.time() - ts_val)
        except Exception: age = None
        if age is not None and age <= 3600.0 and age > GUARD_MAX_TICK_AGE_SEC:
            info["reasons"].append(f"stale_feed({age:.0f}s)")
    if closes.size >= 2:
        atr = calc_atr(highs, lows, closes, 10); jump = abs(float(closes[-1]) - float(closes[-2]))
        if atr > 0 and jump > atr * GUARD_MAX_PRICE_JUMP_ATR: info["reasons"].append("abnormal_jump")
        if closes.size >= 8:
            last8 = closes[-8:]
            if float(np.max(last8) - np.min(last8)) < 1e-12: info["reasons"].append("flat_feed")
        if closes.size >= 20:
            atr_values = []
            for i in range(10, closes.size):
                atr_values.append(calc_atr(highs[:i+1], lows[:i+1], closes[:i+1], 10))
            if len(atr_values) >= 5:
                cur_atr = atr_values[-1]
                med_atr = float(np.median(atr_values[:-1]))
                if med_atr > 0 and cur_atr > med_atr * GUARD_VOL_SPIKE_MULT:
                    info["reasons"].append(f"vol_spike({cur_atr/med_atr:.1f}x)")
    if info["reasons"]: info["ok"] = False
    return info

# ================== المحرك ==================
def build_future_candle(opens, highs, lows, closes, symbol, persist=True, apply_gates=True,
                        threshold_override=None, disabled_models=None, use_online=True):
    if not FUTURE_CANDLE_ENABLED: return None
    n = closes.size
    if n < 60 or not (opens.size == highs.size == lows.size == closes.size): return None
    cal = get_future_cal(); regime = detect_market_regime(closes, highs, lows)
    now_dt = datetime.now(TZ_DISPLAY)
    hour = int(now_dt.strftime("%H"))
    dow = now_dt.weekday()
    threshold = float(threshold_override) if threshold_override is not None else cal.adaptive_threshold(regime=regime, hour=hour, dow=dow)
    direction, confidence_raw, agreement, votes = _fc_ensemble(opens, highs, lows, closes, symbol=symbol,
                                                                disabled_models=disabled_models, use_online=use_online)
    confidence = cal.calibrate_confidence(confidence_raw, regime=regime, hour=hour, dow=dow) if apply_gates else confidence_raw
    c_last = float(closes[-1]); atr = calc_atr(highs, lows, closes, 10)
    if atr <= 0: atr = max(abs(c_last) * 0.0002, 1e-5)
    vetoes = []
    if direction == "NEUTRAL": vetoes.append("no_consensus")
    if confidence < threshold: vetoes.append(f"confidence_below_threshold({confidence:.1f}<{threshold:.1f})")
    if agreement < FUTURE_MIN_MODEL_AGREEMENT: vetoes.append(f"low_agreement({agreement}<{FUTURE_MIN_MODEL_AGREEMENT})")
    if FUTURE_VETO_ON_CONFLICT:
        winner_conf = next((float(v.get("confidence", 0.0)) for v in votes.values() if v["side"] == direction), 0.0)
        for name, v in votes.items():
            if v["side"] != "NEUTRAL" and v["side"] != direction:
                v_conf = float(v.get("confidence", 0.0))
                if v_conf >= 75.0 and v_conf > winner_conf + 10.0:
                    vetoes.append(f"strong_conflict_{name}"); break
    if FUTURE_VETO_ON_LOW_VOL:
        up, mid, low = bollinger_bands(closes, 20, 2.0)
        if up is not None and low is not None and (up - low) < max(atr * BUILD_FUTURE_LOW_VOL_ATR_MULT, 1e-9):
            vetoes.append("low_volatility_squeeze")
    if FUTURE_VETO_ON_SPIKE and is_spike_candle(opens, highs, lows, closes, atr): vetoes.append("spike_candle")
    if FUTURE_VETO_ON_ANALOG_WEAK:
        av = votes.get("analog", {})
        if av.get("side") == "NEUTRAL": vetoes.append("analog_weak")
    mtf_info = None; ev_info = None; guard_info = None; payout_val = get_asset_payout(symbol)
    if apply_gates and direction != "NEUTRAL":
        if GUARD_ENABLED:
            guard_info = compute_guard_info(symbol, closes, highs, lows)
            if guard_info and not guard_info.get("ok"):
                vetoes.append("guard:" + ",".join(guard_info.get("reasons", [])))
        if MIN_PAYOUT_PCT > 0 and payout_val is not None and payout_val < MIN_PAYOUT_PCT:
            vetoes.append(f"low_payout({payout_val:.0f}%<{MIN_PAYOUT_PCT:.0f}%)")
        if is_account_locked(): vetoes.append("profit_locked")
        if MTF_ENABLED and regime == "TREND":
            mtf_info = compute_mtf_info(symbol, direction)
            if mtf_info.get("conflict"):
                opp = [f"{tf}:{val}" for tf, val in mtf_info.get("tfs", {}).items() if val in ("CALL", "PUT") and val != direction]
                vetoes.append("mtf_conflict(" + ",".join(opp) + ")")
        if EV_GATE_ENABLED:
            ev_info = compute_ev_gate(symbol)
            if ev_info.get("enabled") and not ev_info.get("ok") and ev_info.get("reason"):
                vetoes.append(ev_info["reason"])
    conf_factor = _fc_clamp((confidence - 50.0) / 50.0, 0.0, 1.0)
    if direction == "CALL":
        proj_close = c_last + atr * (0.45 + 0.55 * conf_factor)
        proj_high = max(proj_close, c_last) + atr * (0.25 + 0.20 * conf_factor)
        proj_low = min(proj_close, c_last) - atr * 0.20
    elif direction == "PUT":
        proj_close = c_last - atr * (0.45 + 0.55 * conf_factor)
        proj_low = min(proj_close, c_last) - atr * (0.25 + 0.20 * conf_factor)
        proj_high = max(proj_close, c_last) + atr * 0.20
    else:
        proj_close = c_last; proj_high = c_last + atr * 0.3; proj_low = c_last - atr * 0.3
    body_pct = _fc_clamp(abs(proj_close - c_last) / max(abs(c_last), 1e-9) * 100.0, 0.0, 100.0)
    range_pct = _fc_clamp((proj_high - proj_low) / max(abs(c_last), 1e-9) * 100.0, 0.0, 100.0)
    analog_v = votes.get("analog", {}); analog_hit = 0.0; analog_samples = 0
    note = analog_v.get("note", "")
    if note.startswith("vote="):
        try:
            for p in note.split(","):
                if p.startswith("hit="): analog_hit = float(p.split("=")[1])
                if p.startswith("k="): analog_samples = int(p.split("=")[1])
        except Exception: pass
    fc = FutureCandle(
        symbol=symbol, open_p=c_last, high_p=proj_high, low_p=proj_low, close_p=proj_close,
        direction=direction, confidence=round(float(confidence), 1),
        body_pct=round(body_pct, 3), range_pct=round(range_pct, 3),
        model_votes=votes, agreement=int(agreement), vetoes=vetoes,
        adaptive_threshold=round(float(threshold), 1),
        analog_hit_rate=round(float(analog_hit), 3), analog_samples=int(analog_samples),
        ts=time.time(), mtf_info=mtf_info, ev_info=ev_info, regime=regime, guard_info=guard_info, payout_pct=payout_val,
    )
    if persist and FUTURE_LOG_TO_DB and direction != "NEUTRAL": fc.id = CandleStore().insert_future_candle(fc)
    return fc

def evaluate_future_trade(opens, highs, lows, closes, symbol):
    fc = build_future_candle(opens, highs, lows, closes, symbol)
    if not fc: return None, {"reason": "future_candle_none", "future_candle": None}
    if fc.vetoes: return None, {"reason": "future_veto:" + "|".join(fc.vetoes), "future_candle": fc}
    if fc.direction == "NEUTRAL": return None, {"reason": "future_neutral", "future_candle": fc}
    return fc.direction, {
        "confidence": fc.confidence, "agreement": fc.agreement, "future_candle": fc,
        "regime": fc.regime, "reason": "future_ok", "patterns": [], "pattern_score": 0.0,
        "projection": {"direction": fc.direction, "confidence": fc.confidence,
                       "proj_close": fc.close_p, "proj_high": fc.high_p, "proj_low": fc.low_p},
    }

def record_future_outcome_from_trade(trade_meta, actual_close, actual_high=None, actual_low=None):
    fc = trade_meta.get("future_candle")
    if not fc or fc.direction == "NEUTRAL": return
    actual_side = "CALL" if actual_close > fc.open_p else ("PUT" if actual_close < fc.open_p else "TIE")
    try:
        if fc.id: CandleStore().record_future_outcome(fc.id, actual_close, actual_high, actual_low)
    except Exception as exc: print(f"[FC-REC-DB-ERR] {exc}")
    hour = int(datetime.fromtimestamp(fc.ts, tz=TZ_DISPLAY).strftime("%H"))
    dow = datetime.fromtimestamp(fc.ts, tz=TZ_DISPLAY).weekday()
    try: get_future_cal().record(fc.direction, actual_side, fc.confidence,
                                  regime=getattr(fc, "regime", "RANGE"), hour=hour, dow=dow)
    except Exception as exc: print(f"[FC-REC-CAL-ERR] {exc}")
    try: update_online_weights(getattr(fc, "model_votes", {}), actual_side)
    except Exception as exc: print(f"[OW-UPD-ERR] {exc}")

def evaluate_auto_trade_signal(opens, highs, lows, closes, symbol=None):
    return evaluate_future_trade(opens, highs, lows, closes, symbol or "UNKNOWN")

def _strength_label(conf):
    if conf >= 86.0: return "قوية جداً"
    if conf >= 78.0: return "قوية"
    return "متوسطة"

async def maybe_guard_balance(app, chat_id):
    bal = STATE.account_balance
    if not isinstance(bal, (int, float)): return
    last = getattr(STATE, "_last_guard_balance", None)
    if last == bal: return
    STATE._last_guard_balance = bal
    locked, reason, msg = check_profit_lock(bal)
    if locked:
        STATE.auto_trade_enabled = False
        if app and chat_id and msg:
            await tg_send_text(app, chat_id, msg + "\n◈ تم إيقاف التنفيذ التلقائي تلقائياً.",
                               reply_markup=build_notice_keyboard())
# ============================================================
# Part 3: Backtest, Ablation, Parsers, EngineState
# ============================================================

BT_REASONS = Counter()
_BT_LOCK = threading.Lock()

def _run_backtest_core(limit_candles, disabled_models, use_online, apply_gates=False,
                       snapshot_file=None):
    store = CandleStore()
    disabled = set(disabled_models or []) | {"microstruct"}
    res = {}
    with _BT_LOCK:
        BT_REASONS.clear()
    candles_per_trade = max(1, TRADE_DURATION_SEC // max(CONFIG["timeframe_sec"], 1))
    for sym in SYMBOLS:
        o, h_, l, c = store.load_full_ohlc(sym, limit_candles + 60, period=CONFIG["timeframe_sec"])
        w = lc = t = sk = 0; n = c.size
        for i in range(60, n - candles_per_trade):
            try:
                fc = build_future_candle(o[:i+1], h_[:i+1], l[:i+1], c[:i+1], sym,
                                         persist=False, apply_gates=apply_gates,
                                         threshold_override=BACKTEST_MIN_CONFIDENCE,
                                         disabled_models=disabled, use_online=use_online)
            except Exception as exc:
                fc = None
                with _BT_LOCK: BT_REASONS[f"error:{type(exc).__name__}: {exc}"[:80]] += 1
            if fc:
                with _BT_LOCK: BT_REASONS.update(v.split("(")[0] for v in fc.vetoes)
            if not fc or fc.vetoes or fc.direction == "NEUTRAL": sk += 1; continue
            entry = float(c[i])
            exit_idx = min(i + candles_per_trade, n - 1)
            exit_p = float(c[exit_idx])
            atr_local = calc_atr(h_[:i+1], l[:i+1], c[:i+1], 10)
            if atr_local <= 0: atr_local = max(abs(entry) * 0.0002, 1e-6)
            slippage_rel = atr_local * BACKTEST_SLIPPAGE_ATR_MULT
            if fc.direction == "CALL":
                diff = exit_p - entry
            else:
                diff = entry - exit_p
            res_r = "WIN" if diff > slippage_rel else ("TIE" if abs(diff) <= slippage_rel else "LOSS")
            if res_r == "WIN": w += 1
            elif res_r == "LOSS": lc += 1
            else: t += 1
        res[sym] = {"W": w, "L": lc, "T": t, "SK": sk}
    return res

def _fmt_bt_line(name, res):
    tw = sum(v["W"] for v in res.values()); tl = sum(v["L"] for v in res.values())
    tt = sum(v["T"] for v in res.values()); sk = sum(v["SK"] for v in res.values())
    dec = tw + tl
    wr = (tw / dec * 100.0) if dec > 0 else 0.0
    breakeven = 100.0 / (1.0 + PAYOUT_PCT / 100.0)
    ev_pct = wr - breakeven if dec > 0 else 0.0
    emoji = "✅" if ev_pct > 0 else ("⚠️" if ev_pct > -2 else "❌")
    return (f"◈ <b>{h(name)}:</b> <b>{wr:.1f}%</b> {emoji} | EV: <b>{ev_pct:+.1f}%</b> "
            f"(W:{tw}/L:{tl}/T:{tt}) | مُتجاهل: <code>{sk}</code>")

def run_backtest_summary(limit_candles: int = 150) -> str:
    start = time.time()
    res = _run_backtest_core(limit_candles, [], True, apply_gates=False)
    duration = time.time() - start
    lines = ["🔔 <b>إشعار — Backtest محرك الشمعة المستقبلية (8 نماذج)</b>"]
    for sym, d in res.items():
        dec = d["W"] + d["L"]; wr = (d["W"] / dec * 100.0) if dec > 0 else 0.0
        lines.append(f"◈ <code>{h(sym)}</code>: <b>{wr:.1f}%</b> (W:{d['W']}/L:{d['L']}/T:{d['T']}) | مُتجاهل: <code>{d['SK']}</code>")
    lines.append(_fmt_bt_line("الإجمالي", res))
    total = sum(v["W"] + v["L"] for v in res.values())
    breakeven = 100.0 / (1.0 + PAYOUT_PCT / 100.0)
    lines.append(f"◈ <b>نقطة التعادل:</b> {breakeven:.1f}% | <b>صفقات محسومة:</b> {total}")
    if BT_REASONS:
        lines.append("◈ <b>أسباب الرفض:</b> " + " | ".join(f"<code>{h(k)}</code> {v}" for k, v in BT_REASONS.most_common(5)))
    if total < 300: lines.append("◈ <i>⚠️ العينة صغيرة: لا تعتمد على هذه النسبة.</i>")
    lines.append(f"◈ <i>مع خصم انزلاق نسبي = ATR × {BACKTEST_SLIPPAGE_ATR_MULT:.2f} | microstruct مُستثنى.</i>")
    lines.append(f"◈ <i>عتبة الثقة: {BACKTEST_MIN_CONFIDENCE:.0f}% | عتبة التوافق: {FUTURE_MIN_MODEL_AGREEMENT} | مدة: {duration:.1f}s</i>")
    return "\n".join(lines)

def run_ablation_summary(limit_candles: int = 70) -> str:
    lines = ["🔔 <b>إشعار — Ablation Study (إزالة طبقة كل مرة)</b>"]
    variants = [
        ("كامل", [], True), ("بدون pattern", ["pattern"], True),
        ("بدون stoch", ["stoch"], True), ("بدون analog", ["analog"], True),
        ("بدون microflow", ["microflow"], True), ("بدون trend", ["trend"], True),
        ("بدون meanrev", ["meanrev"], True), ("أوزان ثابتة", [], False),
    ]
    for name, disabled, use_online in variants:
        try:
            res = _run_backtest_core(limit_candles, disabled, use_online, apply_gates=False)
            lines.append(_fmt_bt_line(name, res))
        except Exception as exc:
            lines.append(f"◈ <b>{h(name)}:</b> <code>err:{type(exc).__name__}</code>")
    lines.append("◈ <i>قارن: إذا لم تتحسن بحذف نموذج → فهو يضيف ضجيجاً.</i>")
    return "\n".join(lines)

def run_single_model_test(limit_candles: int = 100) -> str:
    all_models = ["trend", "meanrev", "volrange", "pattern", "stoch", "microflow", "analog"]
    lines = ["🔔 <b>اختبار كل نموذج وحده</b>"]
    for model in all_models:
        disabled = [m for m in all_models if m != model]
        try:
            res = _run_backtest_core(limit_candles, disabled, False, apply_gates=False)
            lines.append(_fmt_bt_line(f"{model} فقط", res))
        except Exception as exc:
            lines.append(f"◈ <b>{h(model)}:</b> <code>err:{type(exc).__name__}</code>")
    return "\n".join(lines)

def backtest_strategy_real(strategy_key: str, limit_candles: int = 200):
    store = CandleStore()
    tf = 15 if strategy_key == "ichi" else 60
    duration = 60 if strategy_key == "ichi" else 120
    candles_per_trade = max(1, duration // tf)
    results = {}
    for sym in SYMBOLS:
        o, h_, l, c = store.load_full_ohlc(sym, limit_candles + 120, period=tf)
        if c.size < 100: continue
        wins = losses = ties = 0
        for i in range(60, c.size - candles_per_trade):
            rows = list(zip(range(i-60, i), o[i-60:i], h_[i-60:i], l[i-60:i], c[i-60:i]))
            try:
                side = ichimoku_signal(rows) if strategy_key == "ichi" else ma_macd_signal(rows)
            except Exception: continue
            if not side: continue
            entry = float(c[i])
            exit_idx = min(i + candles_per_trade, c.size - 1)
            exit_p = float(c[exit_idx])
            if (side == "CALL" and exit_p > entry) or (side == "PUT" and exit_p < entry):
                wins += 1
            elif exit_p == entry: ties += 1
            else: losses += 1
        dec = wins + losses
        results[sym] = {"W": wins, "L": losses, "T": ties,
                        "WR": wins / dec * 100 if dec else 0, "samples": dec}
    return results

# ================== Order rejection/ack detection ==================
ORDER_REJECT_PATTERNS = (
    re.compile(r"\bfail(?:ed)?[_\s]?open[_\s]?order\b", re.I),
    re.compile(r"\bopen[_\s]?order[_\s]?fail\b", re.I),
    re.compile(r"\border[_\s]?failed\b", re.I),
    re.compile(r"\bnot[_\s]?enough[_\s]?balance\b", re.I),
    re.compile(r"\binsufficient\b", re.I),
    re.compile(r"\basset[_\s]?closed\b", re.I),
    re.compile(r"\btrading[_\s]?closed\b", re.I),
    re.compile(r"\binvalid[_\s]?time\b", re.I),
    re.compile(r"\brejected\b", re.I),
)

def detect_order_rejection(raw_text: str):
    if not raw_text: return None
    for pat in ORDER_REJECT_PATTERNS:
        if pat.search(raw_text):
            return raw_text.strip()[:400]
    return None

def detect_open_order_ack(raw_text: str):
    if not raw_text: return None
    low = raw_text.lower()
    if not any(k in low for k in ("successopenorder", "openorder_success", "deal_opened", "open_deal")):
        return None
    data = extract_json_from_frame(raw_text)
    if not data: return None
    req_id = deal_id = None
    if isinstance(data, dict):
        req_id = data.get("requestId") or data.get("request_id")
        deal_id = data.get("dealId") or data.get("deal_id") or data.get("id")
    elif isinstance(data, list) and len(data) >= 2 and isinstance(data[1], dict):
        req_id = data[1].get("requestId") or data[1].get("request_id")
        deal_id = data[1].get("dealId") or data[1].get("deal_id") or data[1].get("id")
    if req_id is None and deal_id is None:
        return None
    return {"request_id": str(req_id).strip() if req_id is not None else None,
            "deal_id": str(deal_id).strip() if deal_id is not None else None}

def capture_balance_dump(raw_msg):
    if not DUMP_ACCOUNT_FRAMES: return
    try:
        if isinstance(raw_msg, str):
            low = raw_msg.lower()
            if any(k in low for k in BALANCE_HINT_KEYS) or any(k in low for k in ("uid", "isdemo", "profile", "account", "auth")):
                print(f"[DUMP-ACCT] {raw_msg[:500]}")
        elif isinstance(raw_msg, bytes) and len(raw_msg) < 2000:
            text = raw_msg.decode("utf-8", errors="ignore").lower()
            if any(k in text for k in BALANCE_HINT_KEYS) or any(k in text for k in ("uid", "isdemo", "profile", "account", "auth")):
                print(f"[DUMP-ACCT-BIN] len={len(raw_msg)} text={text[:300]!r}")
    except Exception as exc: print(f"[DUMP-ACCT-ERR] {exc}")

BALANCE_KEYS_DEMO = ("demoBalance", "demo_balance", "demoWallet")
BALANCE_KEYS_REAL = ("realBalance", "real_balance", "realWallet")
BALANCE_KEYS_FALLBACK = ("wallet", "cash", "equity", "accountBalance", "account_balance")
BALANCE_KEYS_LAST = ("balance",)
ALL_BALANCE_KEYS = BALANCE_KEYS_DEMO + BALANCE_KEYS_REAL + BALANCE_KEYS_FALLBACK + BALANCE_KEYS_LAST
UID_KEYS = ("uid", "userId", "user_id", "accountId", "account_id")
ISDEMO_KEYS = ("isDemo", "is_demo", "isdemo", "demo")

def _coerce_float(v):
    if isinstance(v, bool): return None
    if isinstance(v, (int, float)): return float(v)
    if isinstance(v, str):
        s = v.strip().replace(",", "").replace("$", "")
        if not s: return None
        try: return float(s)
        except ValueError: return None
    return None

def _coerce_int_bool(v):
    if isinstance(v, bool): return int(v)
    if isinstance(v, (int, float)): return int(bool(v))
    if isinstance(v, str):
        sv = v.strip().lower()
        if sv in ("1", "true", "yes", "demo"): return 1
        if sv in ("0", "false", "no", "real", "live"): return 0
    return None

def _parse_balance_frame_text(text: str):
    if not text: return None
    s = text.strip()
    if s.startswith("451-"): s = s[4:].strip()
    elif s.startswith("451"): s = s[3:].strip()
    if s and s[0] in "[{":
        try: return json.loads(s)
        except json.JSONDecodeError: pass
    return None

def _is_known_fake(val):
    if val is None: return True
    try: return round(float(val), 2) in {round(x, 2) for x in KNOWN_FAKE_BALANCES}
    except Exception: return False

def parse_account_info(raw_msg):
    text = raw_msg.decode("utf-8", errors="ignore") if isinstance(raw_msg, bytes) else str(raw_msg or "")
    if not text: return {}
    data = _parse_balance_frame_text(text)
    if data is None: data = extract_json_from_frame(text)
    found = {}; candidates = {}
    def _walk(obj, src="json"):
        if isinstance(obj, dict):
            for k in UID_KEYS:
                if k in obj and obj[k] is not None and "uid" not in found: found["uid"] = str(obj[k]).strip()
            for k in ISDEMO_KEYS:
                if k in obj and obj[k] is not None:
                    iv = _coerce_int_bool(obj[k])
                    if iv is not None: found["is_demo"] = iv
            for k in ALL_BALANCE_KEYS:
                if k in obj:
                    val = _coerce_float(obj[k])
                    if val is not None and (k not in candidates or val > candidates[k][0]): candidates[k] = (val, src)
            for v in obj.values():
                if isinstance(v, (dict, list)): _walk(v, src)
        elif isinstance(obj, list):
            if len(obj) >= 2 and isinstance(obj[0], str):
                tag = obj[0].lower()
                if tag in ("balance", "updatebalance", "demobalance", "realbalance", "wallet", "cash", "equity"):
                    val = _coerce_float(obj[1]) if not isinstance(obj[1], (dict, list)) else None
                    if val is not None:
                        key_map = {"demobalance": "demoBalance", "realbalance": "realBalance",
                                   "wallet": "wallet", "cash": "cash", "equity": "equity"}
                        key = key_map.get(tag, "balance")
                        if key not in candidates or val > candidates[key][0]: candidates[key] = (val, f"tag:{tag}")
                    elif isinstance(obj[1], dict): _walk(obj[1], src)
                elif tag in ("auth", "successauth", "profile", "user", "account", "updateaccount", "updateprofile") and isinstance(obj[1], dict):
                    _walk(obj[1], src)
            for it in obj:
                if isinstance(it, (dict, list)): _walk(it, src)
    if data is not None: _walk(data, "json")
    if data is None and not candidates:
        for key in ALL_BALANCE_KEYS:
            pat = re.compile(r'"' + re.escape(key) + r'"\s*:\s*("?)([0-9]+(?:\.[0-9]+)?)\1', re.IGNORECASE)
            for m in pat.finditer(text):
                val = _coerce_float(m.group(2))
                if val is not None and (key not in candidates or val > candidates[key][0]): candidates[key] = (val, "regex")
    is_demo_val = found.get("is_demo", IS_DEMO)
    preferred = BALANCE_KEYS_DEMO if is_demo_val == 1 else BALANCE_KEYS_REAL
    for group in (preferred, BALANCE_KEYS_FALLBACK, BALANCE_KEYS_LAST):
        for k in group:
            if k in candidates:
                v, _ = candidates[k]
                if not _is_known_fake(v): found["balance"] = v; break
        if "balance" in found: break
    return found

def _norm_sym(sym): return sym.replace("/", "").replace("_", "").replace("#", "").lower()
def _normalize_ts(ts_val): return ts_val / 1000.0 if ts_val > 1e12 else ts_val

def _try_decode_encoded_text(token):
    s = token.strip().strip('"').strip("'")
    if len(s) >= 20 and len(s) % 2 == 0 and HEX_RE.match(s):
        try: return json.loads(bytes.fromhex(s).decode("utf-8", errors="strict"))
        except Exception: pass
    if len(s) >= 20 and B64_RE.match(s) and ("=" in s or any(c.isdigit() for c in s)):
        padded = s + "=" * ((4 - len(s) % 4) % 4)
        try: return json.loads(base64.b64decode(padded, validate=False).decode("utf-8", errors="strict"))
        except Exception: pass
    return None

def extract_json_from_frame(raw_msg):
    text = (raw_msg.decode("utf-8", errors="ignore") if isinstance(raw_msg, bytes) else str(raw_msg or "")).strip()
    if not text: return None
    if text.startswith("451-"): text = text[4:].strip()
    elif text.startswith("42") and text[2:3] in ("[", "{"): text = text[2:].strip()
    enc = _try_decode_encoded_text(text)
    if enc is not None: return enc
    if text and text[0] in "{[":
        try: return json.loads(text)
        except json.JSONDecodeError: pass
    cleaned = "".join(ch for ch in text if ch.isprintable())
    for s_ch, e_ch in (("[", "]"), ("{", "}")):
        s, e = cleaned.find(s_ch), cleaned.rfind(e_ch)
        if s != -1 and e > s:
            try: return json.loads(cleaned[s:e + 1])
            except json.JSONDecodeError: pass
    return None

def parse_closed_deal_event(raw_msg, only_recent_sec=300):
    text = raw_msg.decode("utf-8", errors="ignore") if isinstance(raw_msg, bytes) else str(raw_msg or "")
    low = text.lower()
    if not any(k in low for k in ("updatecloseddeals", "closeddeal", "deals_closed", "profit", "closeprice", "closeorder", "deals")):
        return []
    data = extract_json_from_frame(text); events = []; cutoff = time.time() - only_recent_sec
    seen_ids = set()
    def _walk(obj):
        if isinstance(obj, dict):
            for key in ("deals", "data", "closedDeals"):
                if isinstance(obj.get(key), list):
                    for item in obj[key]: _walk(item)
            req_id = None; req_id_val = obj.get("requestId") or obj.get("request_id")
            if req_id_val is not None:
                try:
                    if int(req_id_val) != BAD_REQUEST_ID: req_id = req_id_val
                except (ValueError, TypeError): req_id = req_id_val
            if not req_id: req_id = obj.get("id") or obj.get("dealId") or obj.get("deal_id")
            open_ts = obj.get("openTimestamp") or obj.get("opentimestamp") or obj.get("open_timestamp") or obj.get("openTime")
            close_ts = obj.get("closeTimestamp") or obj.get("closetimestamp") or obj.get("close_timestamp") or obj.get("closeTime")
            profit = obj.get("profit")
            win_flag = obj.get("isWin") if "isWin" in obj else obj.get("win")
            close_px = obj.get("closePrice") or obj.get("close_price") or obj.get("exitPrice") or obj.get("closeprice")
            open_px = obj.get("openPrice") or obj.get("open_price") or obj.get("openprice")
            profit_pct = obj.get("percentprofit") or obj.get("percentProfit")
            payout_pct = obj.get("payout") or obj.get("payoutPercent")
            sym_val = obj.get("asset") or obj.get("symbol")
            if req_id is not None and (profit is not None or win_flag is not None or close_px is not None):
                req_str = str(req_id).strip()
                if req_str in seen_ids: return
                ts_check = close_ts if isinstance(close_ts, (int, float)) else open_ts
                if isinstance(ts_check, (int, float)):
                    ts_norm = ts_check / 1000.0 if ts_check > 1e12 else ts_check
                    if ts_norm < cutoff: return
                result = None
                if isinstance(profit, (int, float)): result = "WIN" if profit > 0 else ("LOSS" if profit < 0 else "TIE")
                elif isinstance(win_flag, bool): result = "WIN" if win_flag else "LOSS"
                elif isinstance(win_flag, (int, float)): result = "WIN" if win_flag > 0 else "LOSS"
                if result:
                    seen_ids.add(req_str)
                    ev = {"id": req_str, "result": result}
                    if isinstance(close_px, (int, float)): ev["exit_price"] = float(close_px)
                    if isinstance(open_px, (int, float)): ev["entry_price"] = float(open_px)
                    if isinstance(profit, (int, float)): ev["profit"] = float(profit)
                    if isinstance(profit_pct, (int, float)) and profit_pct > 0:
                        ev["profit_pct"] = float(profit_pct)
                    if isinstance(payout_pct, (int, float)) and 0 < payout_pct <= 200:
                        ev["payout_pct"] = float(payout_pct)
                    if isinstance(sym_val, str) and sym_val.strip(): ev["symbol"] = sym_val.strip()
                    events.append(ev)
        elif isinstance(obj, list):
            for it in obj: _walk(it)
    if data is not None: _walk(data)
    return events

def _looks_like_ts(v): return 1e9 < v < 1e11
def _looks_like_price(v): return 1e-6 < v < 1e7

def _extract_tick_from_item(item, allowed_map):
    if isinstance(item, dict):
        sym = item.get("symbol") or item.get("asset") or item.get("pair")
        price = item.get("price") or item.get("close") or item.get("quote") or item.get("rate")
        ts = item.get("ts") or item.get("timestamp") or item.get("time")
        if isinstance(sym, str) and isinstance(price, (int, float)):
            mapped = allowed_map.get(_norm_sym(sym))
            if mapped:
                ts_val = float(ts) if isinstance(ts, (int, float)) else datetime.now(timezone.utc).timestamp()
                return Tick(mapped, float(price), _normalize_ts(ts_val))
    if isinstance(item, (list, tuple)):
        n = len(item)
        if n == 2 and isinstance(item[0], str) and isinstance(item[1], (int, float)):
            mapped = allowed_map.get(_norm_sym(item[0]))
            if mapped: return Tick(mapped, float(item[1]), datetime.now(timezone.utc).timestamp())
        elif n >= 3 and isinstance(item[0], str) and isinstance(item[1], (int, float)) and isinstance(item[2], (int, float)):
            mapped = allowed_map.get(_norm_sym(item[0]))
            if mapped:
                a, b = float(item[1]), float(item[2])
                if _looks_like_ts(a) and _looks_like_price(b):
                    return Tick(mapped, b, _normalize_ts(a))
                elif _looks_like_price(a) and _looks_like_ts(b):
                    return Tick(mapped, a, _normalize_ts(b))
                else:
                    return None
    return None

def parse_price_payload(raw_msg, target_symbols):
    symbols_list = [target_symbols] if isinstance(target_symbols, str) else list(target_symbols)
    allowed_map = {_norm_sym(s): s for s in symbols_list}
    data = extract_json_from_frame(raw_msg)
    if data is None: return None
    ticks = []
    if isinstance(data, list):
        if len(data) >= 2 and isinstance(data[0], str) and data[0] in ("updateStream", "updateHistory", "updateHistoryNewFast"):
            inner = data[1]
            if isinstance(inner, list):
                for it in inner:
                    t = _extract_tick_from_item(it, allowed_map)
                    if t: ticks.append(t)
            return ticks or None
        for it in data:
            t = _extract_tick_from_item(it, allowed_map)
            if t: ticks.append(t)
            elif isinstance(it, list):
                for sub in it:
                    t2 = _extract_tick_from_item(sub, allowed_map)
                    if t2: ticks.append(t2)
    elif isinstance(data, dict):
        t = _extract_tick_from_item(data, allowed_map)
        if t: ticks.append(t)
    return ticks or None

def parse_binary_update_stream(payload, target_symbols):
    if not payload: return None
    text = payload.decode("utf-8", errors="ignore")
    if text:
        t = parse_price_payload(text, target_symbols)
        if t: return t[0] if isinstance(t, list) else t
    symbols_list = [target_symbols] if isinstance(target_symbols, str) else list(target_symbols)
    allowed_map = {_norm_sym(s): s for s in symbols_list}
    try:
        for m in re.compile(rb'\[\s*"([^"]+)"\s*,\s*(\d+(?:\.\d+)?)\s*\]').finditer(payload):
            mapped = allowed_map.get(_norm_sym(m.group(1).decode("utf-8", errors="ignore")))
            if mapped: return Tick(mapped, float(m.group(2)), datetime.now(timezone.utc).timestamp())
        for m in re.compile(rb'\[\s*"([^"]+)"\s*,\s*(\d+(?:\.\d+)?)\s*,\s*(\d+(?:\.\d+)?)\s*\]').finditer(payload):
            mapped = allowed_map.get(_norm_sym(m.group(1).decode("utf-8", errors="ignore")))
            if mapped:
                a, b = float(m.group(2)), float(m.group(3))
                if _looks_like_ts(a) and _looks_like_price(b):
                    return Tick(mapped, b, _normalize_ts(a))
                elif _looks_like_price(a) and _looks_like_ts(b):
                    return Tick(mapped, a, _normalize_ts(b))
    except Exception: pass
    return None

def parse_history_payload(payload, target_symbols, expected_period=None):
    text = payload.decode("utf-8", errors="ignore")
    data = extract_json_from_frame(text) if text else None
    if data is None:
        try: data = json.loads(payload.decode("utf-8"))
        except Exception: return None
    if not isinstance(data, dict): return None
    symbols_list = [target_symbols] if isinstance(target_symbols, str) else list(target_symbols)
    allowed_map = {_norm_sym(s): s for s in symbols_list}
    asset = data.get("asset") or data.get("symbol")
    mapped_sym = allowed_map.get(_norm_sym(str(asset))) if asset else symbols_list[0]
    if not mapped_sym: return None
    period = int(data.get("period") or expected_period or TIMEFRAME_SEC)
    if isinstance(data.get("data"), list):
        ts_list, o_list, h_list, l_list, c_list = [], [], [], [], []
        for c in data["data"]:
            if isinstance(c, dict) and all(c.get(k) is not None for k in ("time", "open", "high", "low", "close")):
                ts_list.append(float(c["time"])); o_list.append(float(c["open"]))
                h_list.append(float(c["high"])); l_list.append(float(c["low"]))
                c_list.append(float(c["close"]))
        if ts_list:
            if len(ts_list) > 1 and ts_list[0] > ts_list[-1]:
                ts_list.reverse(); o_list.reverse(); h_list.reverse(); l_list.reverse(); c_list.reverse()
            return {"type": "candles", "symbol": mapped_sym, "period": period,
                    "timestamps": ts_list, "open": o_list, "high": h_list, "low": l_list, "close": c_list}
    if isinstance(data.get("history"), list):
        return {"type": "ticks", "symbol": mapped_sym, "period": period, "pairs": data["history"]}
    return None

def build_ws_headers(): return {"Origin": ORIGIN, "User-Agent": USER_AGENT}

def parse_json_compact(raw_val, label):
    try: return json.dumps(json.loads(raw_val), separators=(",", ":"))
    except json.JSONDecodeError as exc:
        print(f"[{label}-ERR] {exc}"); return None

class FatalAuthError(Exception): pass
class StaleStreamError(Exception): pass

STRATEGIES = {"otc_engine": "محرك OTC الجديد (1m تنفيذ + 5m اتجاه)"}
VIDEO_STRATEGIES = {}
STRATEGY_FILE = "strategy_v2.txt"
ICHI_TF = 15

def _load_strategy():
    try:
        with open(STRATEGY_FILE, encoding="utf-8") as f: v = f.read().strip()
        return "otc_engine"
    except OSError: return "otc_engine"

# ================== EngineState ==================
class EngineState:
    def __init__(self):
        self._lock = threading.RLock()
        self.signals_enabled = True
        self.auto_trade_enabled = AUTO_TRADE_DEFAULT
        self.selected_symbol = SYMBOL if SYMBOL in SYMBOLS else (SYMBOLS[0] if SYMBOLS else "EURUSD_otc")
        self.symbol_synced_at = 0.0
        self.last_trade_ts = 0.0
        self.last_reject_notify_ts = 0.0
        self.daily_trades = 0
        self.daily_trades_date = datetime.now(TZ_DISPLAY).strftime("%Y-%m-%d")
        self.consecutive_losses = 0
        self.cooldown_until_ts = 0.0
        self.pending_trades = {}
        self.awaiting_ack_trades = {}
        self.order_trace_remaining = 0
        self.account_uid = str(DEFAULT_UID)
        self.account_balance = None
        self.account_is_demo = IS_DEMO
        self.last_tick = None
        self.last_ticks_by_symbol = {}
        self.last_projection = None
        self.last_side = None
        self.last_strength = None
        self.total_ticks = 0
        self.connected = False
        self.consecutive_41 = 0
        self.last_41_notified = 0.0
        self.ws = None
        self.last_signal_request_ts = 0.0
        self.ws_log = []
        self.ws_log_max = 500
        self.last_ws_activity = 0.0
        self.history_requested_tfs = set()
        self.pending_entry = None
        self.trade_pairs = set(SYMBOLS)
        self.last_bot_msg_id = None
        self.msg_alias = OrderedDict()
        self.strategy = "otc_engine"
        self.ichi_candles = {}
        self.payout_low_first_seen = {}
        self.payout_low_notify_ts = 0.0
        self.payout_low_notify_state = None
        self.last_tick_mono = 0.0
        self.welcome_media = {}
        self.awaiting_welcome_media = None
        self._history_loaded_once = False  # retained for compatibility with older state snapshots
        self.last_message_mono = 0.0
        self.last_history_request_ts = 0.0
        self.last_history_received_ts = 0.0
        self.last_history_success = False
        self.history_retry_count = 0
        self._history_task = None
        self._history_task_ws = None
        self._history_batch_saved = 0
        self._history_batch_requests = 0
        self._history_retry_task = None
        self._history_retry_after_ts = 0.0
        self.connection_health = {
            "reconnects": 0, "stale_errors": 0, "fatal_auth": 0, "last_connected": 0,
            "last_disconnect_reason": None, "last_disconnect_ts": 0.0, "down_since": None,
            "reconnect_backoff": 2, "total_reconnect_time": 0.0,
        }
        self._stats_cache = {"ts": 0, "data": {}}
        self._monitor_installed = False
        self._analytics_started = False
        self._last_regime = None

STATE = EngineState()

# ================== نظام الوسائط ==================
def _load_welcome_media():
    if os.path.exists(WELCOME_MEDIA_FILE):
        try:
            with open(WELCOME_MEDIA_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict): STATE.welcome_media = data
        except Exception as exc: print(f"[MEDIA-LOAD-ERR] {exc}")

def _save_welcome_media():
    try:
        with open(WELCOME_MEDIA_FILE, "w", encoding="utf-8") as f:
            json.dump(STATE.welcome_media, f, ensure_ascii=False, indent=2)
    except Exception as exc: print(f"[MEDIA-SAVE-ERR] {exc}")

def get_card_media(card_key: str):
    rec = STATE.welcome_media.get(card_key)
    if not isinstance(rec, dict): return None
    if not rec.get("enabled", False): return None
    if not rec.get("file_id"): return None
    return rec

def set_card_media(card_key: str, media_type: str, file_id: str):
    STATE.welcome_media[card_key] = {"type": media_type, "file_id": file_id, "enabled": True, "ts": time.time()}
    _save_welcome_media()

def delete_card_media(card_key: str):
    if card_key in STATE.welcome_media:
        del STATE.welcome_media[card_key]; _save_welcome_media()

def toggle_card_media(card_key: str):
    rec = STATE.welcome_media.get(card_key)
    if isinstance(rec, dict):
        rec["enabled"] = not rec.get("enabled", False); _save_welcome_media()

_load_welcome_media()
# ============================================================
# Part 4: Telegram UI, Sending, Keyboards [FIXED]
# ============================================================

async def send_card(app, chat_id, card_key: str, text: str, reply_markup=None):
    media = get_card_media(card_key)
    if not media: return await send_fresh(app, chat_id, text, reply_markup=reply_markup)
    m_type = media.get("type"); file_id = media.get("file_id")
    if not m_type or not file_id: return await send_fresh(app, chat_id, text, reply_markup=reply_markup)
    caption_ok = len(text) <= 1024
    try:
        if m_type == "photo":
            if caption_ok:
                msg = await app.bot.send_photo(chat_id=chat_id, photo=file_id, caption=text, parse_mode="HTML", reply_markup=reply_markup)
                if UI_CONTEXT.get(): STATE.last_bot_msg_id = msg.message_id
                return msg.message_id
            else:
                await app.bot.send_photo(chat_id=chat_id, photo=file_id)
                return await send_fresh(app, chat_id, text, reply_markup=reply_markup)
        elif m_type == "video":
            if caption_ok:
                msg = await app.bot.send_video(chat_id=chat_id, video=file_id, caption=text, parse_mode="HTML", reply_markup=reply_markup)
                if UI_CONTEXT.get(): STATE.last_bot_msg_id = msg.message_id
                return msg.message_id
            else:
                await app.bot.send_video(chat_id=chat_id, video=file_id)
                return await send_fresh(app, chat_id, text, reply_markup=reply_markup)
        elif m_type == "gif":
            if caption_ok:
                msg = await app.bot.send_animation(chat_id=chat_id, animation=file_id, caption=text, parse_mode="HTML", reply_markup=reply_markup)
                if UI_CONTEXT.get(): STATE.last_bot_msg_id = msg.message_id
                return msg.message_id
            else:
                await app.bot.send_animation(chat_id=chat_id, animation=file_id)
                return await send_fresh(app, chat_id, text, reply_markup=reply_markup)
    except BadRequest as e:
        print(f"[CARD-MEDIA-BADREQ] {card_key}: {e}")
        return await send_fresh(app, chat_id, text, reply_markup=reply_markup)
    except Exception as exc:
        print(f"[CARD-MEDIA-ERR] {card_key}: {exc}")
        return await send_fresh(app, chat_id, text, reply_markup=reply_markup)
    return await send_fresh(app, chat_id, text, reply_markup=reply_markup)

def welcome_banner(user=None) -> str:
    uid = getattr(user, "id", None)
    full_name = (getattr(user, "full_name", "") or getattr(user, "first_name", "") or "").strip()
    if uid and full_name: user_link = f'<a href="tg://user?id={uid}">{h(full_name)}</a>'
    elif uid: user_link = f'<a href="tg://user?id={uid}">المستخدم</a>'
    else: user_link = "عزيزنا"
    bot_link = f'<a href="https://t.me/{h(BOT_USERNAME)}">{h(BOT_DISPLAY_NAME)}</a>'
    return (
        f"أهلاً بك، {user_link}.\n\n"
        "بين يديك اليوم بيئة عمل مؤسسية للتحليل الكمي — لا وعود مبالغة، ولا شعارات فارغة، بل منهج واحد واضح:\n\n"
        "<b>القراءة أولاً، القرار ثانياً، الحماية دائماً.</b>\n\n"
        "ستجد هنا:\n▸ نماذج تحليلية متعددة تعمل بهدوء\n▸ بيانات لحظية من مصادر موثوقة\n▸ حوكمة صارمة وإدارة مخاطر لا تتفاوض\n\n"
        "ثقتك مسؤولية نتشرف بها، والانضباط هو لغتنا المشتركة.\n\n"
        f"— فريق {bot_link}"
    )

def admin_panel_text() -> str:
    return ("⚙️ <b>لوحة المبرمج</b>\n\nمرحباً بك في لوحة تحكم OTC Pulse.\n"
            "هنا تُدار الوسائط وإعدادات النظام بشكل كامل — دون الحاجة إلى تعديل الكود.\n\n"
            "اختر القسم الذي تريد إدارته من الأزرار أدناه.")

def media_settings_text() -> str:
    return ("🎬 <b>إعدادات الوسائط</b>\n\nهنا تُدار وسائط الكليشات — صورة أو فيديو أو GIF أو بدون.\n\n"
            "لكل كليشة في النظام وسائطها الخاصة التي تظهر معها تلقائياً عند إرسالها.\n\n"
            "اختر الكليشة التي تريد إدارة وسائطها من الأزرار أدناه.")

def card_media_text(card_key: str) -> str:
    info = WELCOME_MEDIA_CARDS.get(card_key, {})
    name = info.get("name", card_key); desc = info.get("desc", "")
    return (f"🎬 <b>وسائط {h(name)}</b>\n\n{h(desc)}\n\n"
            "اختر الفئة التي تريد رفعها — سيطلب منك البوت إرسال الوسائط مباشرة بعد ذلك.")

def upload_media_prompt_text(card_key: str, media_type: str) -> str:
    info = WELCOME_MEDIA_CARDS.get(card_key, {})
    name = info.get("name", card_key)
    type_lbl = {"photo": "صورة", "video": "فيديو", "gif": "متحركة GIF"}.get(media_type, media_type)
    note_extra = ""
    if media_type == "photo": note_extra = "▸ يجب أن تكون الصورة بصيغة صورة عادية (لا ملف)\n"
    elif media_type == "video": note_extra = "▸ يجب أن يكون الفيديو بصيغة فيديو عادي (لا ملف)\n"
    elif media_type == "gif": note_extra = "▸ يجب أن تكون بصيغة GIF متحركة (ليس صورة ثابتة)\n"
    return (f"🖼 <b>رفع {type_lbl} — {h(name)}</b>\n\n"
            f"أرسل {type_lbl} الآن كرسالة عادية في المحادثة.\n\n"
            f"ملاحظات:\n{note_extra}▸ سيتم حفظها تلقائياً\n▸ يمكنك استبدالها في أي وقت")

def upload_success_text(card_key: str, media_type: str) -> str:
    info = WELCOME_MEDIA_CARDS.get(card_key, {})
    name = info.get("name", card_key)
    type_lbl = {"photo": "صورة", "video": "فيديو", "gif": "متحركة GIF"}.get(media_type, media_type)
    return (f"✅ <b>تم حفظ {type_lbl} — {h(name)}</b>\n\n"
            f"الـ {type_lbl} الجديدة أصبحت مفعّلة، وستظهر تلقائياً مع كليشة {h(name)} عند إرسالها.\n\n"
            "يمكنك الآن:\n▸ 👁 معاينة لاختبار\n▸ 🔄 استبدال لرفع وسائط جديدة\n▸ 🗑 حذف الوسائط")

def system_settings_text() -> str:
    return ("⚙️ <b>إعدادات النظام</b>\n\nهنا تُدار الإعدادات التي تؤثر على سلوك النظام.\n\n"
            "يمكنك من هذا القسم:\n▸ تشغيل/إيقاف التنفيذ التلقائي\n▸ إدارة حماية الحساب\n"
            "▸ اختيار الاستراتيجية النشطة\n▸ جلب التاريخ\n▸ عرض حالة النظام\n▸ ضبط الإطار الزمني\n\n"
            "اختر من الأزرار أدناه.")

def backtest_settings_text() -> str:
    return ("📊 <b>إعدادات Backtest</b>\n\nهنا تُدار عمليات الاختبار التاريخي للشمعة المستقبلية.\n\n"
            "يمكنك من هذا القسم:\n▸ تشغيل اختبار كامل للنماذج على بيانات تاريخية\n"
            "▸ إجراء Ablation Study لإزالة كل نموذج بدوره\n▸ اختبار كل نموذج وحده\n"
            "▸ اختبار الاستراتيجيات (ichi/ma)\n▸ تصفير سجل الاختبار السابق\n\n"
            "اختر من الأزرار أدناه.")

def session_settings_text() -> str:
    return ("🔑 <b>إعدادات الجلسة</b>\n\nجلسة الاتصال تُستخدم للمصادقة على البيانات اللحظية من المنصة.\n\n"
            "عند انتهاء الجلسة، يتوقف الاتصال، ويتطلب الأمر تحديثها.\n\n"
            "الاستخدام:\n<code>/update_session &lt;session_value&gt;</code>\n\n"
            "أو اضغط الزر أدناه وسيُطلب منك إرسال الجلسة الجديدة.")

def restart_confirm_text() -> str:
    return ("🔄 <b>إعادة تشغيل المحرك</b>\n\nسيتم إغلاق الاتصال الحالي وإعادة فتحه من جديد.\n\n"
            "ملاحظات:\n▸ تُحفظ جميع الإعدادات والوسائط\n▸ لا تُفقد أي بيانات\n▸ العملية تستغرق ثوانٍ قليلة")

# ================== أزرار ==================
def _tg_user_link(user) -> str:
    if user is None: return "المستخدم"
    uid = getattr(user, "id", None)
    name = (getattr(user, "first_name", "") or "").strip()
    uname = (getattr(user, "username", "") or "").strip()
    if uname: return f'<a href="tg://user?id={uid}">@{h(uname)}</a>'
    if name: return f'<a href="tg://user?id={uid}">{h(name)}</a>'
    return f'<a href="tg://user?id={uid}">المستخدم {uid}</a>'

def _btn(text: str, callback_data: str, style: str = "primary") -> InlineKeyboardButton:
    safe_text = html.escape(str(text), quote=False)
    if style in ("primary", "success", "danger"):
        try: return InlineKeyboardButton(safe_text, callback_data=callback_data, api_kwargs={"style": style})
        except TypeError: pass
    return InlineKeyboardButton(safe_text, callback_data=callback_data)

def account_summary_line():
    mode_lbl = "QT Demo" if STATE.account_is_demo else "Real"
    bal_txt = f"${STATE.account_balance:,.2f}" if isinstance(STATE.account_balance, (int, float)) else "—"
    lock_txt = " | 🔒" if is_account_locked() else ""
    return f"<b>الحساب:</b> <code>{h(mode_lbl)}</code> | <b>ID:</b> <code>{h(STATE.account_uid)}</code> | <b>الرصيد:</b> <code>{h(bal_txt)}</code>{lock_txt}"

def account_summary_line_no_balance():
    mode_lbl = "QT Demo" if STATE.account_is_demo else "Real"
    return f"<b>الحساب:</b> <code>{h(mode_lbl)}</code> | <b>ID:</b> <code>{h(STATE.account_uid)}</code>"

UI_CONTEXT = contextvars.ContextVar("ui_context", default=False)

def back_button(style: str = "danger"): return [_btn("رجوع", "back_main", style=style)]

def build_main_keyboard():
    rows = [
        [_btn("🔮 الشمعة المستقبلية", "future_now", style="success"), _btn("📊 تحليل الزوج الآن", "analyze_selected_pair", style="primary")],
        [_btn("💱 الأزواج", "pairs_menu", style="primary"), _btn("🎯 الاستراتيجيات", "strategies", style="success")],
        [_btn("🧪 Backtest", "backtest_menu", style="success"), _btn("📈 الرسم البياني", "chart_menu", style="primary")],
        [_btn("👤 الحساب", "account_menu", style="success"), _btn("⚙️ الإعدادات", "settings_menu", style="primary")],
        [_btn("📊 التحليلات", "analytics_menu", style="primary"), _btn("🔧 لوحة المبرمج", "admin_panel", style="success")],
        [_btn("👁 وضع المراقبة", "mon", style="primary")],
        [_btn("♻️ تصفير الصفقات", "reset_trades", style="success")],
        [_btn("🔄 إعادة تشغيل المحرك", "restart_confirm", style="danger")],
    ]
    return InlineKeyboardMarkup(rows)

def build_analytics_keyboard():
    rows = [
        [_btn("📈 PnL اليوم", "analytics_pnl", style="success"), _btn("📊 Calibration", "analytics_cal", style="primary")],
        [_btn("🕐 أداء الساعات", "analytics_hours", style="primary"), _btn("🎯 مقارنة الاستراتيجيات", "analytics_strat", style="primary")],
        [_btn("🔬 خسائر متتالية", "analytics_streaks", style="primary")],
        back_button("primary"),
    ]
    return InlineKeyboardMarkup(rows)

def build_admin_keyboard():
    rows = [
        [_btn("🎬 إعدادات الوسائط", "media_settings", style="success"), _btn("⚙️ إعدادات النظام", "system_settings", style="primary")],
        [_btn("📊 إعدادات Backtest", "backtest_settings", style="success"), _btn("🔑 إعدادات الجلسة", "session_settings", style="primary")],
        [_btn("🔄 إعادة تشغيل المحرك", "restart_confirm", style="danger")],
        back_button("primary"),
    ]
    return InlineKeyboardMarkup(rows)

def build_media_settings_keyboard():
    rows = []
    cards = list(WELCOME_MEDIA_CARDS.items())
    for i in range(0, len(cards), 2):
        pair = cards[i:i+2]; row = []
        for key, info in pair:
            has_media = key in STATE.welcome_media and STATE.welcome_media[key].get("enabled", False)
            prefix = "✓ " if has_media else ""
            row.append(_btn(prefix + "🎬 " + info["name"], f"media_card|{key}", style="success" if has_media else "primary"))
        rows.append(row)
    rows.append(back_button("primary"))
    return InlineKeyboardMarkup(rows)

def build_card_media_keyboard(card_key: str):
    rec = STATE.welcome_media.get(card_key)
    rows = [
        [_btn("🖼 رفع صورة", f"media_upload|{card_key}|photo", style="success"), _btn("🎬 رفع فيديو", f"media_upload|{card_key}|video", style="primary")],
        [_btn("🎞 رفع GIF", f"media_upload|{card_key}|gif", style="primary")],
    ]
    if rec and rec.get("enabled") and rec.get("file_id"):
        rows.append([_btn("👁 معاينة", f"media_preview|{card_key}", style="primary"), _btn("🗑 حذف الوسائط", f"media_delete|{card_key}", style="danger")])
    rows.append([_btn("🔙 رجوع لإعدادات الوسائط", "media_settings", style="primary")])
    return InlineKeyboardMarkup(rows)

def build_upload_cancel_keyboard():
    return InlineKeyboardMarkup([[_btn("🔙 إلغاء", "media_settings", style="danger")]])

def build_system_settings_keyboard():
    rows = [
        [_btn("🤖 إيقاف التلقائي" if STATE.auto_trade_enabled else "🤖 تفعيل التلقائي", "toggle_auto_trade", style="danger" if STATE.auto_trade_enabled else "success")],
        [_btn("🎯 الاستراتيجيات", "strategies", style="primary"), _btn("📦 جلب التاريخ", "history_all", style="primary")],
        [_btn("📊 حالة النظام", "status", style="primary"), _btn("👤 معلومات الحساب", "account_info", style="success")],
        [_btn("📊 إحصائيات اليوم", "stats", style="primary"), _btn("📊 التحليلات المتقدمة", "analytics_menu", style="primary")],
        [_btn("🔙 رجوع للوحة المبرمج", "admin_panel", style="primary")],
    ]
    return InlineKeyboardMarkup(rows)

def build_backtest_settings_keyboard():
    rows = [
        [_btn("🧪 تشغيل Backtest", "backtest_now", style="success"), _btn("🔬 Ablation Study", "ablation_now", style="primary")],
        [_btn("🎯 اختبار كل نموذج", "single_model_now", style="primary"), _btn("📊 اختبار الاستراتيجيات", "strat_backtest_now", style="primary")],
        [_btn("🗑 تصفير السجل", "reset_backtest", style="danger")],
        [_btn("🔙 رجوع للوحة المبرمج", "admin_panel", style="primary")],
    ]
    return InlineKeyboardMarkup(rows)

def build_session_settings_keyboard():
    rows = [
        [_btn("🔑 تحديث الجلسة الآن", "update_session_prompt", style="success")],
        [_btn("🔙 رجوع للوحة المبرمج", "admin_panel", style="primary")],
    ]
    return InlineKeyboardMarkup(rows)

def build_restart_confirm_keyboard():
    return InlineKeyboardMarkup([[_btn("✅ تأكيد إعادة التشغيل", "restart_do", style="success"), _btn("🔙 إلغاء", "back_main", style="danger")]])

def build_pairs_keyboard():
    buttons = [_btn(("✓ " if p == STATE.selected_symbol else "") + p, f"select_pair|{p}",
                    style="success" if p == STATE.selected_symbol else "primary") for p in SYMBOLS]
    rows = [buttons[i:i + 2] for i in range(0, len(buttons), 2)]
    rows.append([_btn("📊 تحليل الزوج الآن", "analyze_selected_pair", style="success")])
    rows.append(back_button("danger"))
    return InlineKeyboardMarkup(rows)

def build_notice_keyboard(): return InlineKeyboardMarkup([back_button("primary")])

def build_signal_keyboard(symbol, side):
    rows = [
        [_btn("✅ ادخلت الصفقة", f"entry|{symbol}|{side}", style="success"), _btn("❌ تجاهلت", f"skip|{symbol}|{side}", style="danger")],
        [_btn("💱 اختيار الزوج", "pairs_menu", style="primary"), _btn("📊 حالة النظام", "status", style="primary")],
        back_button("danger"),
    ]
    return InlineKeyboardMarkup(rows)

def build_strategy_keyboard():
    rows = [[_btn(f"{name}: {'مفعّلة' if STATE.strategy == k else 'معطّلة'}", f"strat|{k}")] for k, name in STRATEGIES.items()]
    rows += [[_btn("📊 تقرير المحرك", "mtf|report"), _btn("🧪 تعليمات Replay", "mtf|backtest")]]
    return InlineKeyboardMarkup(rows + [back_button()])

def build_chart_keyboard():
    rows = [
        [_btn("📈 آخر 5 شموع", f"last5|{STATE.selected_symbol}", style="primary")],
        [_btn("🧠 أنماط الشموع", "patterns_now", style="primary")],
        back_button("primary"),
    ]
    return InlineKeyboardMarkup(rows)

def build_account_keyboard():
    rows = [
        [_btn("👤 معلومات الحساب", "account_info", style="success")],
        [_btn("📊 إحصائيات اليوم", "stats", style="primary")],
        back_button("primary"),
    ]
    return InlineKeyboardMarkup(rows)

def build_settings_keyboard():
    rows = [
        [_btn("🤖 إيقاف التلقائي" if STATE.auto_trade_enabled else "🤖 تفعيل التلقائي", "toggle_auto_trade", style="danger" if STATE.auto_trade_enabled else "success")],
        [_btn("📦 جلب التاريخ", "history_all", style="primary")],
        [_btn("📊 حالة النظام", "status", style="primary")],
        back_button("primary"),
    ]
    return InlineKeyboardMarkup(rows)

# ================== كليشات نصية ==================
def status_text():
    sym = STATE.selected_symbol
    last = STATE.last_ticks_by_symbol.get(sym) or STATE.last_tick
    last_price = fmt(last.price) if last else "—"
    last_ts = format_display_time(last.ts) if last else "—"
    db_total = CandleStore().count_candles(sym)
    db_periods = CandleStore().count_candles_all_periods(sym)
    periods_txt = ", ".join(f"{k}s:{v}" for k, v in db_periods.items()) if db_periods else "—"
    auto_txt = "🟢 مفعل" if STATE.auto_trade_enabled else "🔴 متوقف"
    fc_acc = CandleStore().future_accuracy()
    acc_txt = f"{fc_acc['accuracy']*100:.1f}% ({fc_acc['samples']})" if fc_acc.get("accuracy") is not None else "—"
    pay = get_asset_payout(sym)
    pay_txt = f"{pay:.0f}%" if isinstance(pay, (int, float)) else "—"
    pay_flag = " ⚠️" if (isinstance(pay, (int, float)) and MIN_PAYOUT_PCT > 0 and pay < MIN_PAYOUT_PCT) else ""
    lock_txt = "🔒 مقفل" if is_account_locked() else "🔓 مفتوح"
    base = ACCOUNT_GUARD.get("day_start_balance")
    base_txt = f"${float(base):,.2f}" if isinstance(base, (int, float)) else "—"
    pend = "⏳ قيد التأكيد" if STATE.pending_entry else "—"
    health = STATE.connection_health
    health_line = f"◈ 🔌 <b>الصحة:</b> reconnects <code>{health['reconnects']}</code> | stale <code>{health['stale_errors']}</code>\n"
    try:
        shadow_learning = get_otc_engine().db.signal_observation_summary(days=30)
    except Exception:
        shadow_learning = {}
    if OTC_SHADOW_MODE:
        learning_txt = "🟢" if shadow_learning.get("decided", 0) >= 20 else "🟡"
    else:
        learning_txt = "🟢" if ONLINE_WEIGHTS_ENABLED else "🔴"
    mce_txt = ("🟢 جاهز" if MCE_ENABLED and STATE.auto_trade_enabled else
               "⚪ غير نشط مع إيقاف التلقائي" if MCE_ENABLED else "🔴 متوقف")
    return (
        f"╭────────────────────────────╮\n◈ <b>حالة {BOT_DISPLAY_NAME}</b>\n╰────────────────────────────╯\n"
        f"◈ <b>الاتصال:</b> {'🟢 متصل' if STATE.connected else '🔴 غير متصل'}\n◈ {account_summary_line()}\n"
        f"◈ <b>الزوج النشط:</b> <code>{h(sym)}</code> | <b>العائد:</b> <code>{h(pay_txt)}</code>{pay_flag}\n"
        f"◈ <b>التنفيذ التلقائي:</b> <b>{auto_txt}</b> ({STATE.daily_trades}/{MAX_DAILY_TRADES}) | <b>MCE:</b> <code>{h(pend)}</code>\n"
        f"◈ <b>خسائر متتالية:</b> <code>{STATE.consecutive_losses}</code>\n"
        f"◈ <b>الإطار والمدة:</b> <code>{CONFIG['timeframe_sec']}s</code> / <code>{TRADE_DURATION_SEC}s</code>\n"
        f"◈ <b>آخر سعر:</b> <code>{h(last_price)}</code>\n◈ <b>آخر وقت:</b> <code>{h(last_ts)}</code>\n"
        f"◈ <b>التكات:</b> <code>{STATE.total_ticks}</code>\n◈ <b>الشموع (إجمالي):</b> <code>{db_total}</code>\n"
        f"◈ <b>حسب الإطار:</b> <code>{h(periods_txt)}</code>\n"
        f"◈ <b>دقة الشمعة المستقبلية:</b> <code>{h(acc_txt)}</code>\n"
        f"◈ <b>حماية الحساب:</b> {lock_txt} | <b>بداية اليوم:</b> <code>{h(base_txt)}</code>\n"
        f"{health_line}"
        f"◈ <b>MTF:</b> {'🟢' if MTF_ENABLED else '🔴'} | <b>EV:</b> {'🟢' if EV_GATE_ENABLED else '🔴'} | "
        f"<b>🧠 التعلم:</b> {learning_txt} | <b>🛡️ حرس:</b> {'🟢' if GUARD_ENABLED else '🔴'} | "
        f"<b>MCE:</b> {h(mce_txt)}"
    )

def stats_text():
    store = CandleStore(); sym = STATE.selected_symbol
    rows = store.today_signals(); ts = store.trade_stats()
    fc_acc = store.future_accuracy()
    acc_txt = f"{fc_acc['accuracy']*100:.1f}% ({fc_acc['samples']})" if fc_acc.get("accuracy") is not None else "—"
    ev = compute_ev_gate(sym); ev_txt = "—"
    if ev.get("enabled"):
        wr_s = f"{ev['winrate']}%" if ev.get("winrate") is not None else "—"
        ev_txt = (f"WR {wr_s} / عتبة {ev.get('threshold')}% (عائد {ev.get('payout'):.0f}% / {ev.get('samples', 0)} عينة)"
                  if isinstance(ev.get("payout"), (int, float)) else f"WR {wr_s} / عتبة {ev.get('threshold')}%")
    pay = get_asset_payout(sym)
    pay_txt = f"{pay:.0f}%" if isinstance(pay, (int, float)) else "—"
    pnl = store.pnl_summary(days=1)
    pnl_line = ""
    if pnl:
        pnl_line = (f"◈ 💰 <b>PnL اليوم:</b> <code>${pnl.get('total_pnl', 0):+.2f}</code> | "
                    f"<b>PF:</b> <code>{pnl.get('profit_factor', 0):.2f}</code>\n")
    return (
        f"╭────────────────────────────╮\n◈ <b>الإحصائيات — الأداء الفعلي</b>\n╰────────────────────────────╯\n"
        f"◈ {account_summary_line()}\n◈ <b>الزوج:</b> <code>{h(sym)}</code> | <b>العائد:</b> <code>{h(pay_txt)}</code>\n"
        f"◈ <b>الإشارات:</b> <code>{len(rows)}</code>\n◈ <b>الصفقات:</b> <code>{STATE.daily_trades}/{MAX_DAILY_TRADES}</code>\n"
        f"◈ <b>Win Rate:</b> <b>{ts['win_rate']:.1f}%</b> (W:<code>{ts['wins']}</code> / L:<code>{ts['losses']}</code> / T:<code>{ts['ties']}</code> / P:<code>{ts['pending']}</code>)\n"
        f"{pnl_line}"
        f"◈ <b>دقة الشمعة المستقبلية:</b> <code>{h(acc_txt)}</code>\n"
        f"◈ <b>التنفيذ:</b> <code>{h(execution_report())}</code>\n"
        f"◈ <b>بوابة EV:</b> <code>{h(ev_txt)}</code>\n"
        f"◈ <b>الشموع:</b> <code>{store.count_candles(sym)}</code>"
    )

def account_info_text(user=None) -> str:
    if STATE.connected: session_txt = "🟢 تعمل"
    elif STATE.consecutive_41 > 0: session_txt = "🔴 مرفوضة — حدّثها"
    else: session_txt = "🟡 بانتظار الاتصال"
    return ("🔔 <b>معلومات الحساب</b>\n"
            f"◈ {account_summary_line()}\n"
            f"◈ <b>حماية الحساب:</b> {'🔒 مقفل' if is_account_locked() else '🔓 مفتوح'}\n"
            f"◈ <b>الزوج النشط:</b> <code>{h(STATE.selected_symbol)}</code>\n"
            f"◈ <b>الإطار الزمني:</b> <code>{CONFIG['timeframe_sec']}s</code>\n"
            f"◈ <b>الجلسة:</b> {session_txt}\n"
            f"◈ <b>الاتصال:</b> {'🟢 متصل' if STATE.connected else '🔴 غير متصل'}\n"
            f"◈ <b>المشغل:</b> {_tg_user_link(user)}")

MODEL_DESCRIPTIONS = {
    "trend": "Trend Following — يتبع EMA/MACD",
    "meanrev": "Mean Reversion — ارتداد من الحواف",
    "volrange": "Volatility Range — قوة الحركة",
    "pattern": "Candlestick Patterns — أنماط الشموع",
    "stoch": "Stochastic — تشبع",
    "microflow": "Micro Flow — اتجاه آخر 12 شمعة",
    "analog": "Analog Matching — يشبه السوق بماضيه",
    "microstruct": "Microstructure — Volume Profile + Sweep",
}

def build_future_card(fc, sym, live_price=None):
    if not fc: return f"🔔 <b>إشعار — لا يمكن بناء الشمعة المستقبلية الآن ({h(sym)})</b>"
    dir_emoji = "🟢📈" if fc.direction == "CALL" else ("🔴📉" if fc.direction == "PUT" else "⚪")
    veto_txt = ", ".join(fc.vetoes) if fc.vetoes else "لا يوجد"
    vote_lines = [f"◈ • <b>{h(name)}:</b> <code>{h(v['side'])}</code> ({v['confidence']}%) <i>{h(MODEL_DESCRIPTIONS.get(name, v['note']))}</i>"
                  for name, v in fc.model_votes.items()]
    if not vote_lines: vote_lines = ["◈ <i>لا توجد أصوات</i>"]
    live_line = f"◈ 💵 <b>السعر اللحظي:</b> <code>{live_price:.5f}</code>\n" if isinstance(live_price, (int, float)) else ""
    mtf_line = ""
    if getattr(fc, "mtf_info", None):
        tf_parts = [f"{tf}s:{val}" for tf, val in fc.mtf_info.get("tfs", {}).items()]
        mtf_line = f"◈ 🧭 <b>MTF:</b> <code>{h(', '.join(tf_parts))}</code>\n"
    ev_line = ""
    if getattr(fc, "ev_info", None) and fc.ev_info.get("enabled"):
        ev = fc.ev_info
        wr_txt = f"{ev.get('winrate')}%" if ev.get("winrate") is not None else "—"
        ev_line = f"◈ ⚖️ <b>EV Gate:</b> WR <code>{wr_txt}</code> / عتبة <code>{ev.get('threshold')}%</code> ({ev.get('samples', 0)} عينة)\n"
    guard_line = ""
    if getattr(fc, "guard_info", None) and fc.guard_info.get("enabled"):
        g = fc.guard_info
        g_reasons = ", ".join(g.get("reasons", [])) or "ok"
        guard_line = f"◈ 🛡️ <b>Guard:</b> {'✅' if g.get('ok') else '⛔'} <code>{h(g_reasons)}</code>\n"
    pay_val = getattr(fc, "payout_pct", None)
    if pay_val is None and getattr(fc, "ev_info", None): pay_val = fc.ev_info.get("payout")
    payout_line = f"◈ 💹 <b>العائد:</b> <code>{pay_val:.0f}%</code>\n" if isinstance(pay_val, (int, float)) else ""
    lock_line = "◈ 🔒 <b>الحساب مقفل — حماية الأرباح</b>\n" if is_account_locked() else ""
    return (
        f"╭────────────────────────────╮\n◈ 🔮 <b>الشمعة المستقبلية — {h(sym)}</b>\n╰────────────────────────────╯\n"
        f"◈ {account_summary_line()}\n"
        f"◈ {dir_emoji} <b>الاتجاه:</b> <b>{h(fc.direction)}</b> | <b>الثقة المعايَرة:</b> <code>{fc.confidence}%</code> | <b>البيئة:</b> <code>{h(getattr(fc, 'regime', 'RANGE'))}</code>\n"
        f"◈ 🧠 <b>التوافق:</b> <code>{fc.agreement}/{len(fc.model_votes)}</code> | <b>العتبة التكيفية:</b> <code>{fc.adaptive_threshold}%</code>\n"
        f"{payout_line}{lock_line}"
        f"◈ 📊 <b>Open:</b> <code>{fc.open_p:.5f}</code> → <b>Close:</b> <code>{fc.close_p:.5f}</code>\n"
        f"◈ 🔺 <b>High:</b> <code>{fc.high_p:.5f}</code> | <b>Low:</b> <code>{fc.low_p:.5f}</code>\n"
        f"◈ 📏 <b>Body:</b> <code>{fc.body_pct:.3f}%</code> | <b>Range:</b> <code>{fc.range_pct:.3f}%</code>\n"
        f"◈ 🧬 <b>Analog:</b> <code>{fc.analog_hit_rate*100:.0f}%</code> ({fc.analog_samples} samples)\n"
        f"◈ 🚫 <b>الفيتوهات:</b> <code>{h(veto_txt)}</code>\n{live_line}{guard_line}{mtf_line}{ev_line}"
        f"◈ ─── <b>تصويت النماذج (بأوزان متعلّمة):</b>\n" + "\n".join(vote_lines) + "\n"
        f"◈ ⏱️ <b>المدة:</b> <code>{TRADE_DURATION_SEC}s</code>"
    )

# ================== دوال الإرسال ==================
async def sync_active_symbol(ws, symbol: str):
    if not ws or not symbol: return
    try:
        period = int(CONFIG.get("timeframe_sec", TIMEFRAME_SEC))
        msg1 = f"42{json.dumps(['changeSymbol', {'asset': symbol, 'period': period}], separators=(',', ':'))}"
        await ws.send(msg1); _ws_push_log("SEND", WS_URL, "txt", msg1); await asyncio.sleep(1.0)
        msg2 = f"42{json.dumps(['subscribeSymbol', symbol], separators=(',', ':'))}"
        await ws.send(msg2); _ws_push_log("SEND", WS_URL, "txt", msg2)
        STATE.symbol_synced_at = time.time()
    except Exception as exc: print(f"[SYNC-SYM-ERR] {exc}")

async def send_open_order(ws, symbol: str, side: str, amount: float, duration_sec: int, is_demo: int = 1):
    """
    [FIX #1] async def بدل def (كان await داخل دالة عادية)
    [FIX #2] فصل json.dumps إلى متغيرات (كان f-string متعدد الأسطر)
    """
    if not ws: return False, "ws_not_connected"
    if symbol not in SYMBOLS or not str(symbol).lower().endswith("_otc"): return False, f"invalid_or_non_otc_symbol:{symbol}"
    action = "call" if side.upper() == "CALL" else "put"
    request_id = int(time.time() * 1000) + secrets.randbelow(1000)

    change_payload = json.dumps(
        ['changeSymbol', {'asset': symbol, 'period': int(duration_sec)}],
        separators=(',', ':'),
    )
    change_raw = "42" + change_payload

    order_payload = json.dumps(
        ['openOrder', {
            'asset': symbol,
            'amount': float(amount),
            'action': action,
            'isDemo': int(is_demo),
            'requestId': request_id,
            'optionType': 100,
            'time': int(duration_sec),
        }],
        separators=(',', ':'),
    )
    order_raw = "42" + order_payload

    try:
        await ws.send(change_raw)
        _ws_push_log("SEND", WS_URL, "txt", change_raw)
        await asyncio.sleep(1.0)
        await ws.send(order_raw)
        _ws_push_log("SEND", WS_URL, "txt", order_raw)
        STATE.order_trace_remaining = 6
        return True, str(request_id)
    except Exception as exc:
        print(f"[AUTO-TRADE ERR] {exc}")
        return False, str(exc)

_MPL_AVAILABLE = None
def _ensure_mpl():
    global _MPL_AVAILABLE
    if _MPL_AVAILABLE is not None: return _MPL_AVAILABLE
    try:
        import matplotlib
        matplotlib.use("Agg")
        _MPL_AVAILABLE = True
    except ImportError:
        _MPL_AVAILABLE = False
    return _MPL_AVAILABLE

def render_trade_chart_png(symbol: str, side: str, entry_price: float, exit_price: float | None = None, title: str = ""):
    if not _ensure_mpl(): return None
    import matplotlib.pyplot as plt
    rows = CandleStore().load_candles_for_chart(symbol, 35)
    if not rows or len(rows) < 5: return None
    closes = [float(r[4]) for r in rows]; xs = list(range(len(closes)))
    fig = None
    try:
        fig, ax = plt.subplots(figsize=(8, 4), dpi=130)
        fig.patch.set_facecolor("#070d19"); ax.set_facecolor("#0b1324")
        ax.plot(xs, closes, color="#38bdf8", linewidth=2, label="Close")
        ax.axhline(entry_price, color="#facc15", linestyle="--", linewidth=1.3, label=f"Entry {entry_price:.5f}")
        if exit_price is not None:
            is_win = (side == "CALL" and exit_price > entry_price) or (side == "PUT" and exit_price < entry_price)
            ax.axhline(exit_price, color="#22c55e" if is_win else "#ef4444", linestyle="-.", linewidth=1.4, label=f"Exit {exit_price:.5f}")
        ax.set_title(title or f"{symbol} — {side}", color="#e2e8f0", fontsize=11, pad=10)
        ax.tick_params(colors="#94a3b8", labelsize=8)
        for spine in ax.spines.values(): spine.set_color("#1e293b")
        ax.grid(color="#1e293b", linestyle=":", linewidth=0.6)
        ax.legend(facecolor="#0f172a", edgecolor="#334155", labelcolor="#e2e8f0", fontsize=8)
        buf = io.BytesIO(); plt.tight_layout()
        plt.savefig(buf, format="png", facecolor=fig.get_facecolor()); buf.seek(0)
        return buf
    except Exception as exc:
        print(f"[CHART-RENDER-ERR] {exc}"); return None
    finally:
        if fig is not None: plt.close(fig)

async def send_official_trade_photo(app, chat_id, symbol: str, side: str, stage: str,
                                     entry_price: float, exit_price: float | None = None,
                                     extra_line: str = "", profit: float | None = None,
                                     duration: int = TRADE_DURATION_SEC, is_close: bool = None):
    if not app or not chat_id: return
    if is_close is None: is_close = (exit_price is not None)
    now_str = datetime.now(TZ_DISPLAY).strftime('%H:%M:%S')
    bal_block = account_summary_line_no_balance() if is_close else account_summary_line()
    profit_line = ""
    if profit is not None:
        if profit > 0: profit_line = f"◈ 💰 <b>الربح:</b> <code>+${profit:.2f}</code>\n"
        elif profit < 0: profit_line = f"◈ 💰 <b>الخسارة:</b> <code>${profit:.2f}</code>\n"
        else: profit_line = f"◈ 💰 <b>النتيجة:</b> <code>$0.00</code>\n"
    caption = (
        f"🔔 <b>إشعار معزول — {h(stage)}</b>\n◈ ⏰ <b>الوقت:</b> <code>{now_str}</code>\n◈ {bal_block}\n"
        f"◈ <b>الزوج:</b> <code>{h(symbol)}</code>\n◈ <b>الاتجاه:</b> <b>{h(side)}</b>\n"
        f"◈ <b>سعر الدخول:</b> <code>{entry_price:.5f}</code>\n"
        + (f"◈ <b>سعر الإغلاق:</b> <code>{exit_price:.5f}</code>\n" if exit_price is not None else "")
        + profit_line + (f"◈ {extra_line}\n" if extra_line else "")
        + f"◈ <b>المدة:</b> <code>{duration}s</code>"
    )
    img = render_trade_chart_png(symbol, side, entry_price, exit_price, f"{symbol} | {stage}")
    try:
        if img:
            msg = await app.bot.send_photo(chat_id=chat_id, photo=img, caption=caption, parse_mode="HTML", reply_markup=build_notice_keyboard())
            if UI_CONTEXT.get(): STATE.last_bot_msg_id = msg.message_id
        else: await send_fresh(app, chat_id, caption, reply_markup=build_notice_keyboard())
    except Exception as exc: print(f"[CHART-SEND-ERR] {exc}")

async def safe_delete_message(query=None, message=None):
    try:
        if query and query.message: await query.message.delete()
        elif message: await message.delete()
    except Exception: pass

async def safe_delete_update_message(update: Update):
    try:
        if update and update.message: await update.message.delete()
    except Exception: pass

async def send_fresh(app, chat_id, text, reply_markup=None):
    if not app or not chat_id: return None
    try:
        msg = await app.bot.send_message(chat_id=chat_id, text=text, parse_mode="HTML", disable_web_page_preview=True, reply_markup=reply_markup)
        if UI_CONTEXT.get(): STATE.last_bot_msg_id = msg.message_id
        return msg.message_id
    except BadRequest:
        msg = await app.bot.send_message(chat_id=chat_id, text=re.sub(r"<[^>]+>", "", text), disable_web_page_preview=True, reply_markup=reply_markup)
        if UI_CONTEXT.get(): STATE.last_bot_msg_id = msg.message_id
        return msg.message_id
    except Exception as exc:
        print(f"[TG-SEND-ERR] {exc}"); return None

async def tg_send_text(app, chat_id, text, reply_markup=None):
    return await send_fresh(app, chat_id, text, reply_markup)

async def tg_edit_text(app, chat_id, message_id, text, reply_markup=None):
    if not app or not chat_id or message_id is None: return
    current = STATE.msg_alias.get(message_id, message_id)
    try:
        await app.bot.edit_message_text(chat_id=chat_id, message_id=current, text=text,
                                        parse_mode="HTML", reply_markup=reply_markup,
                                        disable_web_page_preview=True)
        return
    except BadRequest as e:
        msg = str(e).lower()
        if "message is not modified" in msg: return
        if "message to edit not found" in msg or "can't edit" in msg:
            new_id = await send_fresh(app, chat_id, text, reply_markup)
            if new_id:
                STATE.msg_alias[message_id] = new_id
                while len(STATE.msg_alias) > MSG_ALIAS_MAX:
                    STATE.msg_alias.popitem(last=False)
            return
        print(f"[TG-EDIT-BADREQ] {e}")
    except Exception as exc:
        print(f"[TG-EDIT-ERR] {exc}")
    new_id = await send_fresh(app, chat_id, text, reply_markup)
    if new_id:
        STATE.msg_alias[message_id] = new_id
        while len(STATE.msg_alias) > MSG_ALIAS_MAX:
            STATE.msg_alias.popitem(last=False)

def _ws_push_log(direction: str, url: str, kind: str, text: str):
    try:
        STATE.ws_log.append({"ts": time.time(), "dir": direction, "url": url, "kind": kind, "text": text[:2000]})
        if len(STATE.ws_log) > STATE.ws_log_max: STATE.ws_log = STATE.ws_log[-STATE.ws_log_max:]
        STATE.last_ws_activity = time.time()
    except Exception: pass
# ============================================================
# Part 5: Trade Logic, Strategies, MCE, Telegram Handlers
# ============================================================

async def confirm_and_open_trade(app, chat_id, req_str: str, meta: dict, server_confirmed: bool = True):
    if req_str in STATE.pending_trades: return
    store = CandleStore()
    meta = {**meta, "ack_delay": time.time() - (meta.get("opened_ts") or time.time()),
            "server_confirmed": server_confirmed, "opened_ts": meta.get("opened_ts") or time.time()}
    fc = meta.get("future_candle")
    store.insert_trade(req_str, meta["symbol"], meta["side"], meta["amount"], meta["duration_sec"],
                       meta["is_demo"], meta["entry_price"],
                       regime=meta.get("regime", "UNKNOWN"), reason=meta.get("reason", ""),
                       payout_pct=float((meta.get("engine_signal") or {}).get("payout_pct") or get_asset_payout(meta["symbol"]) or PAYOUT_PCT),
                       expected_direction=fc.direction if fc else None,
                       fc_confidence=fc.confidence if fc else None)
    engine_signal = meta.get("engine_signal")
    if isinstance(engine_signal, dict):
        try:
            meta["journal_id"] = get_otc_engine().db.journal_open(
                asset=meta["symbol"], signal=meta["side"], entry_price=meta["entry_price"],
                payout=float(engine_signal.get("payout_pct") or get_asset_payout(meta["symbol"]) or 0),
                expiry_candles=int(meta["duration_sec"] // 60), confidence=float(engine_signal.get("confidence", 0)),
                regime=engine_signal.get("regime", "UNKNOWN"), pattern=engine_signal.get("pattern"),
                features={**engine_signal.get("features", {}), "indicators": engine_signal.get("indicators", {}),
                          "entry_zone": engine_signal.get("entry_zone"), "loss_zone_penalty": engine_signal.get("loss_zone_penalty", 0),
                          "atr": engine_signal.get("atr", 0)})
        except Exception as exc: print(f"[OTC-JOURNAL-OPEN-ERR] {type(exc).__name__}: {exc}")
    STATE.pending_trades[req_str] = {**meta, "done": False}
    fc_txt = (f" | <b>FC:</b> <code>{h(fc.direction)} {fc.confidence}%</code> (<code>{fc.agreement}/{len(fc.model_votes)}</code>)"
              if fc is not None else "")
    asyncio.create_task(send_official_trade_photo(
        app, chat_id, meta["symbol"], meta["side"], "دخول صفقة مؤكدة", meta["entry_price"],
        duration=meta["duration_sec"],
        extra_line=f"<b>المرجع:</b> <code>#{req_str}</code> | <b>البيئة:</b> <code>{h(meta.get('regime','UNKNOWN'))}</code> | "
                   f"<b>الثقة:</b> <code>{meta.get('confidence', 0):.1f}%</code>{fc_txt}",
        is_close=False))
    asyncio.create_task(settle_trade_after_delay(app, chat_id, req_str, meta["symbol"], meta["side"], meta["entry_price"]))

def classify_otc_loss_reason(info, exit_price):
    """Classify a confirmed loss from observed candles after the entry; no synthetic bars."""
    try:
        rows = CandleStore().load_candles_for_chart(info.get("symbol"), 12, period=60)
        opened = float(info.get("opened_ts", 0)); later = [r for r in rows if float(r[0]) >= opened]
        if len(later) >= 2:
            closes = [float(r[4]) for r in later]
            side = str(info.get("side", "")).upper()
            if side == "CALL" and all(b < a for a,b in zip(closes, closes[1:])): return "momentum_continuation"
            if side == "PUT" and all(b > a for a,b in zip(closes, closes[1:])): return "momentum_continuation"
            last = later[-1]; body=abs(float(last[4])-float(last[1])); rng=max(float(last[2])-float(last[3]),1e-12)
            if (rng-body)/rng > .65: return "algorithmic_wick_reversal"
            if side == "CALL" and float(exit_price) < float(info.get("entry_price", exit_price)): return "false_breakout_or_early_entry"
            if side == "PUT" and float(exit_price) > float(info.get("entry_price", exit_price)): return "false_breakout_or_early_entry"
        return "early_entry"
    except Exception:
        return "unclassified_observed_loss"

async def finalize_trade_settlement(app, chat_id, request_id: str, result: str, exit_price: float | None = None,
                                     source: str = "WS", allow_early: bool = False, profit: float | None = None,
                                     server_entry_price: float | None = None, payout_pct: float | None = None):
    req_str = str(request_id).strip()
    info = STATE.pending_trades.get(req_str)
    if not info or info.get("done"): return
    if source == "FALLBACK" and not info.get("server_confirmed"): return
    if source == "WS":
        pass
    else:
        elapsed = time.time() - float(info.get("opened_ts", 0.0))
        required_sec = float(info.get("duration_sec", TRADE_DURATION_SEC))
        if not allow_early and elapsed < required_sec: return
    info["done"] = True
    store = CandleStore()
    if store.get_trade_result(req_str) in ("WIN", "LOSS", "TIE"): return
    entry_price = float(server_entry_price) if isinstance(server_entry_price, (int, float)) else float(info["entry_price"])
    sym = info["symbol"]; side = str(info["side"]).upper(); res_u = result.upper()
    log_execution(req_str, info, server_entry_price)
    if isinstance(payout_pct, (int, float)):
        try: record_asset_payout(sym, payout_pct)
        except Exception as exc: print(f"[PAY-REC-ERR] {exc}")
    last_sym_tick = STATE.last_ticks_by_symbol.get(sym) or STATE.last_tick
    raw_exit = (float(exit_price) if exit_price is not None
                else (float(last_sym_tick.price) if last_sym_tick and (time.time() - last_sym_tick.ts) < 60
                      else entry_price))
    consistent_exit = raw_exit
    inconsistent = False
    if res_u == "WIN":
        if side == "CALL" and raw_exit <= entry_price: consistent_exit = None; inconsistent = True
        elif side == "PUT" and raw_exit >= entry_price: consistent_exit = None; inconsistent = True
    elif res_u == "LOSS":
        if side == "CALL" and raw_exit >= entry_price: consistent_exit = None; inconsistent = True
        elif side == "PUT" and raw_exit <= entry_price: consistent_exit = None; inconsistent = True
    elif res_u == "TIE":
        consistent_exit = entry_price
    if inconsistent:
        print(f"[SETTLE-INCONSISTENT] {req_str}: res={res_u}, entry={entry_price}, raw_exit={raw_exit}, source={source}")
    final_exit = consistent_exit if consistent_exit is not None else raw_exit
    amount = float(info.get("amount", TRADE_AMOUNT))
    payout_used = float(payout_pct or (info.get("engine_signal") or {}).get("payout_pct") or get_asset_payout(sym) or PAYOUT_PCT)
    pnl_usd = 0.0
    if res_u == "WIN": pnl_usd = amount * (payout_used / 100.0)
    elif res_u == "LOSS": pnl_usd = -amount
    balance_after = (STATE.account_balance + pnl_usd) if isinstance(STATE.account_balance, (int, float)) else None
    store.settle_trade(req_str, final_exit, res_u, fallback_meta=info, pnl_usd=pnl_usd, balance_after=balance_after)
    if info.get("journal_id"):
        try:
            loss_reason = classify_otc_loss_reason(info, final_exit) if res_u == "LOSS" else None
            get_otc_engine().db.journal_close(int(info["journal_id"]), res_u, pnl_usd, loss_reason)
            risk_state = get_otc_engine().db.record_risk_result(pnl_usd, OTC_ENGINE_CONFIG.cooldown_losses,
                                                                OTC_ENGINE_CONFIG.cooldown_minutes)
            if risk_state["loss_total"] >= OTC_ENGINE_CONFIG.daily_loss_limit:
                STATE.auto_trade_enabled = False
                print(f"[OTC-RISK-STOP] daily loss limit reached: {risk_state['loss_total']:.2f}")
        except Exception as exc: print(f"[OTC-JOURNAL-CLOSE-ERR] {type(exc).__name__}: {exc}")
    try:
        actual_dir = "CALL" if final_exit > entry_price else ("PUT" if final_exit < entry_price else "TIE")
        def _op():
            store.conn.execute("UPDATE trades SET actual_direction = ? WHERE request_id = ?", (actual_dir, req_str))
            store.conn.commit()
        store._exec_retry(_op, "ACTUAL-DIR")
    except Exception as exc: print(f"[ACTUAL-DIR-ERR] {exc}")
    stats = store.trade_stats()
    try: record_future_outcome_from_trade(info, raw_exit)
    except Exception as exc: print(f"[FC-SETTLE-ERR] {exc}")
    if res_u == "LOSS":
        STATE.consecutive_losses += 1
        if STATE.consecutive_losses >= MAX_CONSECUTIVE_LOSSES:
            STATE.cooldown_until_ts = time.time() + LOSS_COOLDOWN_SEC
            STATE.consecutive_losses = 0
    elif res_u == "WIN": STATE.consecutive_losses = 0
    exit_display = f"{raw_exit:.5f}" if consistent_exit is not None else "—"
    if res_u == "WIN":
        await send_official_trade_photo(app, chat_id, sym, side, "تأكيد ربح الصفقة", entry_price,
                                        consistent_exit if consistent_exit is not None else None,
                                        extra_line=f"<b>المرجع:</b> <code>#{h(req_str)}</code> | <b>Win Rate:</b> <code>{stats['win_rate']:.1f}%</code>",
                                        profit=profit if profit is not None else pnl_usd,
                                        duration=info["duration_sec"], is_close=True)
    elif app and chat_id:
        icon = "🟡" if res_u == "TIE" else "🔴"
        profit_line = f"◈ 💰 <b>الربح/الخسارة:</b> <code>${(profit if profit is not None else pnl_usd):.2f}</code>\n"
        text_res = (
            f"🔔 <b>إشعار معزول — نتيجة الصفقة ({h(source)}): {h(res_u)}</b> {icon}\n"
            f"◈ ⏰ <b>الوقت:</b> <code>{datetime.now(TZ_DISPLAY).strftime('%H:%M:%S')}</code>\n◈ {account_summary_line_no_balance()}\n"
            f"◈ <b>المرجع:</b> <code>#{h(req_str)}</code> | <b>الزوج:</b> <code>{h(sym)}</code>\n"
            f"◈ <b>الاتجاه:</b> <b>{h(side)}</b>\n"
            f"◈ <b>دخول → خروج:</b> <code>{entry_price:.5f}</code> → <code>{exit_display}</code>\n"
            f"{profit_line}◈ <b>Win Rate:</b> <b>{stats['win_rate']:.1f}%</b>"
        )
        await send_card(app, chat_id, "trade_result", text_res, reply_markup=build_notice_keyboard())

async def settle_trade_after_delay(app, chat_id, request_id: str, symbol: str, side: str, entry_price: float):
    req_str = str(request_id).strip()
    info = STATE.pending_trades.get(req_str)
    if not info or not info.get("server_confirmed"): return
    target_end = float(info.get("opened_ts", time.time())) + float(info.get("duration_sec", TRADE_DURATION_SEC))
    await asyncio.sleep(max(1.0, target_end - time.time()) + 5)
    info = STATE.pending_trades.get(req_str)
    if not info or info.get("done"): return
    await asyncio.sleep(20)
    if info.get("done"): return
    last_sym_tick = STATE.last_ticks_by_symbol.get(symbol) or STATE.last_tick
    if last_sym_tick and (time.time() - last_sym_tick.ts) < 60:
        exit_price = float(last_sym_tick.price)
    else:
        exit_price = float(entry_price)
    if side.upper() == "CALL":
        result = "WIN" if exit_price > entry_price else ("TIE" if exit_price == entry_price else "LOSS")
    else:
        result = "WIN" if exit_price < entry_price else ("TIE" if exit_price == entry_price else "LOSS")
    await finalize_trade_settlement(app, chat_id, req_str, result, exit_price=exit_price, source="FALLBACK", allow_early=True)

# ================== الاستراتيجيات ==================
def toggle_strategy(key):
    # Legacy strategy selection is intentionally retired; only the OTC replacement engine is active.
    STATE.strategy = "otc_engine"
    try:
        with open(STRATEGY_FILE, "w", encoding="utf-8") as f: f.write("otc_engine")
    except OSError as exc: print(f"[STRATEGY-SAVE-ERR] {exc}")

def strategy_stats(key):
    store = CandleStore()
    def _op():
        return [x[0] for x in store.conn.execute(
            "SELECT result FROM trades WHERE (CASE WHEN reason IN ('ichi','ma','mtf') THEN reason ELSE 'multi' END) = ? AND result IN ('WIN','LOSS')",
            (key,)).fetchall()]
    res = store._exec_retry(_op, "STRAT") or []
    wins = res.count("WIN")
    return f"{wins}/{len(res)} ({wins / len(res) * 100:.1f}%)" if res else "لا صفقات بعد"

def _check_median_gap(rows, expected_tf, tolerance=1.5):
    if len(rows) < 5: return False
    timestamps = np.array([x[0] for x in rows], dtype=np.float64)
    deltas = np.diff(timestamps)
    if len(deltas) == 0: return False
    median_delta = float(np.median(deltas))
    return (expected_tf * (1.0 / tolerance)) < median_delta < (expected_tf * tolerance)

def ichimoku_signal(rows):
    rows = rows[-60:]
    if len(rows) < 56: return None
    if not _check_median_gap(rows, ICHI_TF, tolerance=2.0): return None
    _, o, h_, l, c = (np.array(x, dtype=np.float64) for x in zip(*rows))
    def mid(i, p):
        start = max(0, i - p + 1)
        return (h_[start:i + 1].max() + l[start:i + 1].min()) / 2.0
    n = len(c) - 1
    diff = [mid(i, 9) - (mid(i - 26, 9) + mid(i - 26, 26)) / 2.0 for i in range(n - 3, n + 1)]
    rsi = rsi_last(c, 14)
    body, rng = c - o, np.maximum(h_ - l, 1e-9)
    if rsi is None or np.any(np.abs(body[-5:]) < rng[-5:] * 0.1): return None
    if np.mean(np.abs(body[-3:]) / rng[-3:]) < 0.6: return None
    if diff[-1] > 0 and min(diff[:-1]) <= 0 and rsi > 50 and np.all(body[-3:] > 0): return "CALL"
    if diff[-1] < 0 and max(diff[:-1]) >= 0 and rsi < 50 and np.all(body[-3:] < 0): return "PUT"
    return None

def ma_macd_signal(rows):
    rows = rows[-120:]
    if len(rows) < 40: return None
    if not _check_median_gap(rows, 60, tolerance=2.0): return None
    o, c = (np.array([x[i] for x in rows], dtype=np.float64) for i in (1, 4))
    _, _, hist = macd_series(c, 12, 26, 9)
    ma, rsi = float(c[-20:].mean()), rsi_last(c, 14)
    if hist is None or rsi is None: return None
    if c[-1] > o[-1] and c[-1] > ma and hist[-2] <= 0 < hist[-1] and rsi > 50: return "CALL"
    if c[-1] < o[-1] and c[-1] < ma and hist[-2] >= 0 > hist[-1] and rsi < 50: return "PUT"
    return None

# ================== استراتيجية الإطارات المتعددة MTF ==================
MTF5_TFS = (300, 900, 3600)
MTF5_DURATION = 300
_MTF5_STATE = {}

def mtf5_resample(m1, tf):
    out, n = {}, {}
    for ts, o, hi, lo, c in m1:
        b = int(ts // tf) * tf
        if b not in out: out[b] = [b, o, hi, lo, c]; n[b] = 1
        else:
            x = out[b]; x[2] = max(x[2], hi); x[3] = min(x[3], lo); x[4] = c; n[b] += 1
    return {b: tuple(v) for b, v in out.items() if n[b] >= 0.8 * tf / 60}

def mtf5_frames(symbol, m1_limit=4000):
    store = CandleStore()
    m1 = store.load_candles_for_chart(symbol, m1_limit, period=60)
    frames = {60: m1}
    for tf in MTF5_TFS:
        merged = {r[0]: tuple(r) for r in store.load_candles_for_chart(symbol, 1500, period=tf)}
        merged.update(mtf5_resample(m1, tf))
        frames[tf] = [merged[k] for k in sorted(merged)]
    return frames

def mtf5_decide(frames, now):
    """قرار عند حد 5 دقائق `now` من الشموع المغلقة قبله فقط. يرجع (side, info)."""
    info = {"trend": "-", "why": ""}
    def closed(tf, count):
        rows = frames[tf]
        end = bisect.bisect_right(rows, now - tf, key=lambda r: r[0])
        return rows[max(0, end - count):end]
    def reject(why):
        info["why"] = why
        return None, info
    m1, m5, m15, h1 = closed(60, 30), closed(300, 30), closed(900, 60), closed(3600, 150)
    if len(h1) < 55 or len(m15) < 40 or len(m5) < 15: return reject("بيانات غير كافية")
    fresh = all(rows[-1][0] == int(now // tf) * tf - tf for rows, tf in ((m5, 300), (m15, 900), (h1, 3600)))
    if not fresh or len(m1) < 30 or now - m1[-27][0] > 33 * 60: return reject("بيانات منقطعة")
    def cols(rows): return [np.array([r[i] for r in rows], dtype=np.float64) for i in (1, 2, 3, 4)]
    _, _, _, c1 = cols(h1)
    e = ema(c1, 50)[-1]
    side = "CALL" if c1[-1] > e else "PUT"
    info["trend"] = side
    sign = 1 if side == "CALL" else -1
    _, h15, l15, c15 = cols(m15)
    raw = np.array([(c15[i] - l15[i-20:i+1].min()) / max(h15[i-20:i+1].max() - l15[i-20:i+1].min(), 1e-9) * 100
                    for i in range(20, len(c15))])
    k = np.convolve(raw, np.ones(5) / 5, mode="valid")
    d = np.convolve(k, np.ones(5) / 5, mode="valid")
    if len(d) < 4: return reject("بيانات غير كافية")
    atr15 = calc_atr(h15, l15, c15, 14)
    if side == "CALL":
        stoch = k[-4:].min() <= 25 and k[-1] > d[-1] and k[-1] < 60
        level = l15[-3:].min() <= l15[-23:-3].min() + 0.5 * atr15
    else:
        stoch = k[-4:].max() >= 75 and k[-1] < d[-1] and k[-1] > 40
        level = h15[-3:].max() >= h15[-23:-3].max() - 0.5 * atr15
    info["stoch"] = round(float(k[-1]), 1)
    if not stoch: return reject("15د: لا توجد فرصة Stochastic")
    if not level: return reject("15د: بعيد عن الدعم/المقاومة")
    o5, h5, l5, c5 = cols(m5)
    atr5 = calc_atr(h5, l5, c5, 10)
    body, rng = (c5[-1] - o5[-1]) * sign, max(h5[-1] - l5[-1], 1e-9)
    info["momentum"] = round(float(body / max(atr5, 1e-9)), 2)
    info["regime"] = detect_market_regime(c5, h5, l5)
    if rng > 3 * atr5: return reject("قفزة غير طبيعية")
    if body < 0.5 * atr5 or body / rng < 0.5: return reject("5د: الزخم ضعيف")
    info["why"] = "تحققت كل الشروط"
    return side, info

def _mtf5_sql(query, args=()):
    store = CandleStore()
    def _op():
        store.conn.execute("""CREATE TABLE IF NOT EXISTS mtf_log (ts REAL, symbol TEXT, trend TEXT, side TEXT, why TEXT,
            stoch REAL, momentum REAL, regime TEXT, payout REAL, price REAL, result TEXT, UNIQUE(ts, symbol))""")
        rows = store.conn.execute(query, args).fetchall(); store.conn.commit(); return rows
    return store._exec_retry(_op, "MTF5") or []

def mtf5_settle(tick):
    for ts, side, price in _mtf5_sql("SELECT ts, side, price FROM mtf_log WHERE symbol=? AND side IS NOT NULL AND result IS NULL AND ts<=?",
                                     (tick.symbol, tick.ts - MTF5_DURATION)):
        move = (tick.price - price) if side == "CALL" else (price - tick.price)
        result = "VOID" if tick.ts - ts > MTF5_DURATION + 15 else ("WIN" if move > 0 else ("LOSS" if move < 0 else "TIE"))
        _mtf5_sql("UPDATE mtf_log SET result=? WHERE ts=? AND symbol=?", (result, ts, tick.symbol))

async def run_mtf5(ws, tick, app, chat_id):
    # Retired: no legacy MTF signal or order path is permitted after cutover.
    return None

def _mtf5_line(name, wins, losses):
    n = wins + losses
    return f"◈ {h(name)}: <code>{wins / n * 100:.1f}%</code> من {n}" if n else f"◈ {h(name)}: لا نتائج"

def mtf5_report():
    total = "SUM(result='WIN'), SUM(result='LOSS')"
    w, l = _mtf5_sql(f"SELECT {total} FROM mtf_log")[0]
    lines = ["📊 <b>تقرير MTF (صفقة 5 دقائق)</b>", _mtf5_line("كل الإشارات", w or 0, l or 0),
             f"◈ نقطة التعادل: {100 / (1 + PAYOUT_PCT / 100):.1f}% عند عائد {PAYOUT_PCT:.0f}%"]
    for col in ("symbol", "regime"):
        for name, w, l in _mtf5_sql(f"SELECT {col}, {total} FROM mtf_log WHERE side IS NOT NULL GROUP BY {col}"):
            lines.append(_mtf5_line(name or "-", w or 0, l or 0))
    lines.append("<b>أسباب القرارات:</b>")
    lines += [f"◈ {h(why)}: {n}" for why, n in _mtf5_sql("SELECT why, COUNT(*) FROM mtf_log GROUP BY why ORDER BY 2 DESC LIMIT 8")]
    lines.append("⏳ أقل من 500 إشارة: لا تحكم.")
    return "\n".join(lines)

def mtf5_backtest():
    wins = losses = 0
    for sym in SYMBOLS:
        frames = mtf5_frames(sym, 20000)
        closes = {r[0]: r[4] for r in frames[60]}
        for ts in list(closes):
            now = ts + 60
            if now % 300: continue
            side, _ = mtf5_decide(frames, now)
            entry, exit_p = closes.get(now - 60), closes.get(now + 240)
            if not side or exit_p is None or exit_p == entry: continue
            if (exit_p > entry) == (side == "CALL"): wins += 1
            else: losses += 1
    return ("🧪 <b>اختبار MTF التاريخي</b>\n" + _mtf5_line("الإجمالي", wins, losses) +
            f"\n◈ نقطة التعادل: {100 / (1 + PAYOUT_PCT / 100):.1f}%\n◈ لا يحاكي تأخير الدخول ولا العائد المتغير.")

async def run_video_strategies(ws, tick, app, chat_id):
    # Retired legacy strategy dispatcher. The OTC replacement is called only from process_tick.
    return None

async def run_one_strategy(ws, tick, app, chat_id, key, tf, duration):
    # Retired legacy execution path.
    return None

async def maybe_timeout_ack(req_str: str, timeout: float):
    await asyncio.sleep(timeout)
    if req_str in STATE.awaiting_ack_trades:
        print(f"[ACK-TIMEOUT] {req_str} — no ACK in {timeout}s")
        STATE.awaiting_ack_trades.pop(req_str, None)

# ================== MCE ==================
_MCE_LOCK = threading.Lock()

def _mce_decision(pending, tick, now=None):
    """Pure MCE gate decision; this function never sends an order."""
    now = time.time() if now is None else float(now)
    if not isinstance(pending, dict) or tick.symbol != pending.get("symbol"):
        return "WAIT", 0.0
    try:
        age = max(0.0, now - float(pending["created_at"]))
        atr = float(pending["atr"])
        entry = float(pending["entry_price"])
        side = str(pending["side"]).upper()
        price = float(tick.price)
    except (KeyError, TypeError, ValueError):
        return "INVALID", 0.0
    if atr <= 0 or side not in ("CALL", "PUT"):
        return "INVALID", 0.0
    if age > MCE_WINDOW_SEC:
        return "EXPIRED", 0.0
    signed_move = (price - entry) * (1.0 if side == "CALL" else -1.0)
    move_atr = signed_move / atr
    if move_atr <= -MCE_MAX_ADVERSE_ATR:
        return "ADVERSE", move_atr
    if age >= MCE_MIN_WAIT_SEC and move_atr >= MCE_MIN_MOVE_ATR:
        return "CONFIRM", move_atr
    return "WAIT", move_atr

async def try_confirm_pending_entry(ws, tick, app, chat_id):
    if not MCE_ENABLED:
        return None
    pending = STATE.pending_entry
    if not pending:
        return None
    decision, move_atr = _mce_decision(pending, tick)
    if decision == "WAIT":
        return None
    STATE.pending_entry = None
    if decision != "CONFIRM":
        print(f"[MCE-CANCEL] symbol={pending.get('symbol')} reason={decision} move_atr={move_atr:.3f}")
        return None
    symbol = pending["symbol"]
    side = pending["side"]
    result = pending["engine_signal"]
    duration = int(result.get("expiry_candles", OTC_EXPIRY_CANDLES)) * 60
    entry = float(tick.price)
    ok, req_info = await send_open_order(ws, symbol, side, TRADE_AMOUNT, duration, IS_DEMO)
    if not ok:
        print(f"[MCE-ORDER-ERR] symbol={symbol} side={side} response={str(req_info)[:240]}")
        return None
    req_str = str(req_info).strip()
    STATE.last_trade_ts = time.time()
    STATE.daily_trades += 1
    meta = {"symbol": symbol, "side": side, "amount": TRADE_AMOUNT, "duration_sec": duration,
            "is_demo": IS_DEMO, "entry_price": entry, "opened_ts": time.time(),
            "confidence": float(result.get("confidence", 0))*100, "agreement": 0,
            "regime": result.get("regime", "UNKNOWN"), "reason": "otc_engine_mce",
            "engine_signal": result}
    print(f"[MCE-CONFIRMED] symbol={symbol} side={side} move_atr={move_atr:.3f}")
    if REQUIRE_SERVER_DEAL_CONFIRM:
        STATE.awaiting_ack_trades[req_str] = meta
        asyncio.create_task(maybe_timeout_ack(req_str, 15.0))
    else:
        await confirm_and_open_trade(app, chat_id, req_str, meta, server_confirmed=False)
    return True

# ================== حراسة المالك ==================
async def only_owner(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat = update.effective_chat
    if not CHAT_ID:
        print("[ONLY-OWNER-WARN] CHAT_ID not set — allowing all (INSECURE)")
        UI_CONTEXT.set(True)
        return
    if chat is None or str(chat.id) != CHAT_ID:
        raise ApplicationHandlerStop
    UI_CONTEXT.set(True)
    query = update.callback_query
    await delete_last_ui(context.application, keep_id=query.message.message_id if query and query.message else None)

async def delete_last_ui(app, keep_id=None):
    mid, STATE.last_bot_msg_id = STATE.last_bot_msg_id, None
    if mid and mid != keep_id:
        try: await app.bot.delete_message(chat_id=CHAT_ID, message_id=mid)
        except Exception: pass

# ================== أوامر Telegram ==================
async def cmd_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await safe_delete_update_message(update)
    await send_card(context.application, CHAT_ID, "welcome", welcome_banner(update.effective_user), reply_markup=build_main_keyboard())

async def cmd_status(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await safe_delete_update_message(update)
    await send_card(context.application, CHAT_ID, "status", status_text(), reply_markup=build_notice_keyboard())

async def cmd_stats(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await safe_delete_update_message(update)
    await send_card(context.application, CHAT_ID, "stats", stats_text(), reply_markup=build_notice_keyboard())

async def cmd_backtest(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await safe_delete_update_message(update)
    await send_card(context.application, CHAT_ID, "backtest", "🧪 استخدم tools/replay.py مع ملف CSV حقيقي لشموع OTC.", reply_markup=build_notice_keyboard())

async def cmd_ablation(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await safe_delete_update_message(update)
    await send_card(context.application, CHAT_ID, "backtest", "🧪 المقارنة قبل/بعد Loss-Zone Memory متاحة عبر tools/replay.py على بيانات OTC حقيقية.", reply_markup=build_notice_keyboard())

async def cmd_signal(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await safe_delete_update_message(update)
    await _request_signal_now(context.application, force=True, target_symbol=STATE.selected_symbol)

async def cmd_future(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await safe_delete_update_message(update)
    await _request_signal_now(context.application, force=True, target_symbol=STATE.selected_symbol)

async def cmd_reset_lock(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await safe_delete_update_message(update)
    reset_account_guard(STATE.account_balance)
    await send_fresh(context.application, CHAT_ID,
        (f"🔔 <b>إشعار — تم فتح قفل الحساب</b>\n◈ <b>الرصيد الحالي:</b> <code>${STATE.account_balance:,.2f}</code>\n"
         "◈ أعد تفعيل التداول التلقائي يدوياً عند الحاجة."
         if isinstance(STATE.account_balance, (int, float)) else "🔔 <b>إشعار — تم فتح قفل الحساب.</b>"),
        reply_markup=build_notice_keyboard())

async def cmd_update_session(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if str(update.effective_chat.id) != CHAT_ID: return
    raw_arg = " ".join(context.args).strip() if context.args else ""
    await safe_delete_update_message(update)
    if not raw_arg:
        await send_fresh(context.application, CHAT_ID,
            "🔔 <b>إشعار — الاستخدام:</b> <code>/update_session &lt;session&gt;</code>",
            reply_markup=build_notice_keyboard()); return
    _write_session(_extract_session_value(raw_arg)); STATE.consecutive_41 = 0
    await send_fresh(context.application, CHAT_ID,
        "🔔 <b>إشعار — تم تحديث الجلسة وإعادة الاتصال.</b>", reply_markup=build_notice_keyboard())
    if STATE.ws:
        try: await STATE.ws.close()
        except Exception: pass

async def cmd_set_timeframe(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if str(update.effective_chat.id) != CHAT_ID or not context.args: return
    await safe_delete_update_message(update)
    try:
        tf = int(context.args[0])
        if tf == 60:
            CONFIG["timeframe_sec"] = 60
            if STATE.ws and STATE.connected:
                asyncio.create_task(sync_active_symbol(STATE.ws, STATE.selected_symbol))
            await send_fresh(context.application, CHAT_ID,
                f"🔔 <b>إشعار — تم ضبط الإطار:</b> <code>{tf}s</code>",
                reply_markup=build_notice_keyboard())
    except ValueError: pass

async def request_history_for_all(ws, notify_app=None, notify_chat=None, notify_msg_id=None):
    if not ws or STATE.ws is not ws: return 0
    STATE.last_history_request_ts = time.time()
    now_ts = int(time.time())
    sent = 0
    for tf in HISTORY_TFS:
        for sym in SYMBOLS:
            if STATE.ws is not ws: return sent
            try:
                msg = f"42{json.dumps(['changeSymbol', {'asset': sym, 'period': tf}], separators=(',', ':'))}"
                if STATE.ws is not ws: return sent
                await ws.send(msg); sent += 1; _ws_push_log("SEND", WS_URL, "txt", msg); await asyncio.sleep(0.05)
                for offset in HISTORY_OFFSETS:
                    if STATE.ws is not ws: return sent
                    msg2 = f"42{json.dumps(['loadHistoryPeriod', {'asset': sym, 'period': tf, 'time': now_ts, 'offset': offset}], separators=(',', ':'))}"
                    await ws.send(msg2); sent += 1
                    STATE._history_batch_requests += 1
                    _ws_push_log("SEND", WS_URL, "txt", msg2); await asyncio.sleep(0.08)
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                print(f"[HIST-ERR] {type(exc).__name__}: {exc}")
                if STATE.ws is not ws: return sent
    try:
        if STATE.ws is not ws: return sent
        restore_msg = f"42{json.dumps(['changeSymbol', {'asset': STATE.selected_symbol, 'period': int(CONFIG.get('timeframe_sec', TIMEFRAME_SEC))}], separators=(',', ':'))}"
        await ws.send(restore_msg); sent += 1; _ws_push_log("SEND", WS_URL, "txt", restore_msg)
    except asyncio.CancelledError:
        raise
    except Exception as exc:
        print(f"[HIST-RESTORE-ERR] {type(exc).__name__}: {exc}")
    if notify_app and notify_chat and notify_msg_id:
        await asyncio.sleep(2.5)
        store = CandleStore(); total_candles = sum(store.count_candles(sym) for sym in SYMBOLS)
        await tg_edit_text(notify_app, notify_chat, notify_msg_id,
                           f"🔔 <b>إشعار — تم جلب التاريخ</b>\n◈ <b>الإجمالي:</b> <code>{total_candles}</code> شمعة",
                           reply_markup=build_notice_keyboard())
    return sent

async def _history_request_worker(ws):
    """Send one socket-bound history batch and judge success after its response window."""
    if STATE.ws is not ws or not STATE.connected:
        return
    STATE.last_history_request_ts = time.time()
    STATE._history_batch_saved = 0
    STATE._history_batch_requests = 0
    STATE.last_history_success = False
    attempt = STATE.history_retry_count + 1
    print(f"[HISTORY] request attempt={attempt}")
    try:
        sent = await request_history_for_all(ws)
        if STATE.ws is not ws or not STATE.connected:
            return
        print(f"[HISTORY] requests sent={STATE._history_batch_requests} frames_sent={sent} attempt={attempt}; waiting=30s")
        await asyncio.sleep(30)
        if STATE.ws is not ws or not STATE.connected:
            return
        if STATE._history_batch_saved > 0:
            STATE.last_history_success = True
            STATE.history_retry_count = 0
            STATE._history_retry_after_ts = 0.0
            print(f"[HISTORY] batch completed saved={STATE._history_batch_saved} requests={STATE._history_batch_requests}")
            retry_task = STATE._history_retry_task
            if retry_task is not None and retry_task is not asyncio.current_task() and not retry_task.done():
                retry_task.cancel()
            STATE._history_retry_task = None
        else:
            STATE.last_history_success = False
            STATE.history_retry_count += 1
            print(f"[HISTORY] batch failed saved=0 requests={STATE._history_batch_requests}")
    except asyncio.CancelledError:
        raise
    except Exception as exc:
        print(f"[HISTORY-ERR] {type(exc).__name__}: {exc}")
    finally:
        if STATE._history_task is asyncio.current_task():
            STATE._history_task = None
            STATE._history_task_ws = None
        if (STATE.ws is ws and STATE.connected and not STATE.last_history_success
                and STATE.history_retry_count >= 3):
            if not STATE._history_retry_after_ts:
                STATE._history_retry_after_ts = time.time() + 600.0
            retry = STATE._history_retry_task
            if retry is None or retry.done():
                STATE._history_retry_task = asyncio.create_task(
                    _delayed_history_retry(ws), name="otc-history-delayed-retry")


async def _start_history_request(ws):
    """Ensure at most one history sender is active, bound to the current socket."""
    if STATE.ws is not ws or not STATE.connected:
        return None
    old = STATE._history_task
    if old is not None and not old.done():
        if STATE._history_task_ws is ws:
            return old
        old.cancel()
        await asyncio.gather(old, return_exceptions=True)
    if STATE.ws is not ws or not STATE.connected:
        return None
    task = asyncio.create_task(_history_request_worker(ws), name="otc-history-request")
    STATE._history_task = task
    STATE._history_task_ws = ws
    return task


async def _delayed_history_retry(ws):
    """Retry history after the remaining cooldown, only on the current socket."""
    try:
        delay = max(0.0, float(STATE._history_retry_after_ts or time.time()) - time.time())
        await asyncio.sleep(delay)
        if (STATE.connected and STATE.ws is ws and not STATE.last_history_success):
            STATE.history_retry_count = 0
            STATE._history_retry_after_ts = 0.0
            print(f"[HISTORY] delayed retry after cooldown={int(delay)}s")
            await _start_history_request(ws)
    except asyncio.CancelledError:
        raise
    finally:
        if STATE._history_retry_task is asyncio.current_task():
            STATE._history_retry_task = None


def get_otc_engine():
    global _OTC_DB, _OTC_ENGINE
    if _OTC_DB is None:
        _OTC_DB = LossZoneDB(OTC_ENGINE_DB_PATH)
        _OTC_ENGINE = OTCSignalEngine(_OTC_DB, OTC_ENGINE_CONFIG)
    return _OTC_ENGINE

def evaluate_otc_signal(symbol, store=None):
    if not str(symbol).lower().endswith("_otc"):
        return {"asset": symbol, "signal": "NO_TRADE", "expiry_candles": OTC_EXPIRY_CANDLES,
                "confidence": 0.0, "entry_zone": None, "loss_zone_penalty": 0.0,
                "reasons": ["OTC_SYMBOLS_ONLY"]}
    store = store or CandleStore()
    rows = store.load_candles_for_chart(symbol, max(OTC_ENGINE_CONFIG.min_1m_candles + 20, 500), period=60)
    payout_record = ASSET_PAYOUTS.get(symbol)
    payout = None
    if isinstance(payout_record, dict):
        payout_ts = float(payout_record.get("ts", 0) or 0)
        if payout_ts > 0 and time.time() - payout_ts <= float(os.getenv("OTC_PAYOUT_MAX_AGE_SEC", "180")):
            payout = float(payout_record.get("payout", 0) or 0)
    return get_otc_engine().evaluate(symbol, rows, payout, now=time.time())

def format_otc_signal(result):
    side = result.get("signal", "NO_TRADE")
    emoji = "🟢" if side == "CALL" else "🔴" if side == "PUT" else "⚪"
    zone = result.get("entry_zone")
    zone_txt = f"{zone['low']:.6f} — {zone['high']:.6f}" if zone else "—"
    reasons = "\n".join(f"◈ {h(x)}" for x in result.get("reasons", []))
    return (f"{emoji} <b>محرك OTC الجديد</b>\n◈ <b>الأصل:</b> <code>{h(result.get('asset'))}</code>\n"
            f"◈ <b>الإشارة:</b> <b>{h(side)}</b>\n◈ <b>الثقة:</b> <code>{float(result.get('confidence',0))*100:.1f}%</code>\n"
            f"◈ <b>الانتهاء:</b> <code>{result.get('expiry_candles', OTC_EXPIRY_CANDLES)} دقيقة</code>\n"
            f"◈ <b>منطقة الدخول:</b> <code>{zone_txt}</code>\n"
            f"◈ <b>عقوبة مناطق الخسارة:</b> <code>{float(result.get('loss_zone_penalty',0)):.3f}</code>\n{reasons}")

async def _request_signal_now(app, force=False, target_symbol: str | None = None):
    now = time.time()
    if not force and now - STATE.last_signal_request_ts < 2.0: return
    STATE.last_signal_request_ts = now
    sym = (target_symbol or STATE.selected_symbol).strip()
    anim_msg_id = await send_fresh(app, CHAT_ID, f"🔔 <b>تحليل OTC الحقيقي لـ</b> <code>{h(sym)}</code>", reply_markup=build_notice_keyboard())
    try:
        result = await asyncio.to_thread(evaluate_otc_signal, sym, CandleStore())
        text = format_otc_signal(result)
        if result.get("signal") in ("CALL", "PUT"):
            STATE.last_projection = {"symbol": sym, "direction": result["signal"], "confidence": result["confidence"]*100,
                                     "regime": result.get("regime"), "otc_signal": result}
            CandleStore().log_signal(sym, result["signal"], _strength_label(result["confidence"]*100),
                                     (result.get("entry_zone") or {}).get("reference"), 0, 0, 0, 0, manual=1)
            await tg_edit_text(app, CHAT_ID, anim_msg_id, text, reply_markup=build_signal_keyboard(sym, result["signal"]))
        else:
            await tg_edit_text(app, CHAT_ID, anim_msg_id, text, reply_markup=build_notice_keyboard())
    except Exception as exc:
        await tg_edit_text(app, CHAT_ID, anim_msg_id, f"⚠️ <b>تعذر التحليل:</b> <code>{h(type(exc).__name__)}</code>", reply_markup=build_notice_keyboard())

# ================== معالج رسائل المبرمج ==================
async def on_admin_media_message(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not STATE.awaiting_welcome_media: return
    if str(update.effective_chat.id) != CHAT_ID: return
    msg = update.message
    if not msg: return
    pending = STATE.awaiting_welcome_media
    card_key = pending.get("card"); media_type = pending.get("type")
    file_id = None
    if media_type == "photo" and msg.photo: file_id = msg.photo[-1].file_id
    elif media_type == "video" and msg.video: file_id = msg.video.file_id
    elif media_type == "gif" and msg.animation: file_id = msg.animation.file_id
    if not file_id: return
    set_card_media(card_key, media_type, file_id)
    STATE.awaiting_welcome_media = None
    try: await msg.delete()
    except Exception: pass
    await send_fresh(context.application, CHAT_ID, upload_success_text(card_key, media_type),
                     reply_markup=build_card_media_keyboard(card_key))

# ================== تحليلات متقدمة ==================
def analytics_pnl_text():
    """Show legacy account PnL and OTC engine journal performance separately."""
    store = CandleStore()
    pnl = store.pnl_summary(days=1)
    pnl7 = store.pnl_summary(days=7)
    try:
        journal_today = get_otc_engine().db.journal_summary(days=1)
        journal_week = get_otc_engine().db.journal_summary(days=7)
    except Exception as exc:
        print(f"[OTC-JOURNAL-PNL-ERR] {type(exc).__name__}: {exc}")
        journal_today = journal_week = {}

    has_legacy = bool(pnl and pnl.get("samples", 0)) or bool(pnl7 and pnl7.get("samples", 0))
    has_journal = bool(journal_today and journal_today.get("samples", 0)) or bool(journal_week and journal_week.get("samples", 0))
    if not has_legacy and not has_journal:
        return "📊 <b>PnL — لا بيانات بعد</b>\nلم تُسجّل نتائج مغلقة حتى الآن."

    lines = ["📊 <b>تحليل الأداء و PnL</b>"]
    if has_legacy:
        lines.append("\n<b>نتائج الصفقات المسجلة في قاعدة trades</b>")
        if pnl and pnl.get("samples", 0):
            lines.append(f"◈ <b>اليوم:</b> <code>${pnl.get('total_pnl', 0):+.2f}</code>")
            lines.append(f"W:{pnl.get('wins', 0)} / L:{pnl.get('losses', 0)} / WR:{pnl.get('win_rate', 0):.1f}%")
            lines.append(f"PF: <code>{pnl.get('profit_factor', 0):.2f}</code> | Max W: ${pnl.get('max_win', 0):.2f} | Max L: ${pnl.get('max_loss', 0):.2f}")
        if pnl7 and pnl7.get("samples", 0):
            lines.append(f"◈ <b>7 أيام:</b> <code>${pnl7.get('total_pnl', 0):+.2f}</code> (WR:{pnl7.get('win_rate', 0):.1f}%)")

    if has_journal:
        lines.append("\n<b>أداء محرك OTC PULSE — سجل الإشارات المؤكدة</b>")
        if journal_today and journal_today.get("samples", 0):
            j = journal_today
            lines.append(f"◈ <b>اليوم:</b> <code>${j['total_pnl']:+.2f}</code>")
            lines.append(f"W:{j['wins']} / L:{j['losses']} / T:{j['ties']} / WR:{j['win_rate']:.1f}%")
            lines.append(f"عدد النتائج: {j['samples']} | قيد الانتظار: {j['pending']}")
            pf = "∞" if j['profit_factor'] == float('inf') else f"{j['profit_factor']:.2f}"
            lines.append(f"Profit Factor: <code>{pf}</code> | Max W: ${j['max_win']:.2f} | Max L: ${j['max_loss']:.2f}")
        if journal_week and journal_week.get("samples", 0):
            j = journal_week
            lines.append(f"◈ <b>7 أيام:</b> <code>${j['total_pnl']:+.2f}</code> (W:{j['wins']} / L:{j['losses']} / WR:{j['win_rate']:.1f}%)")

    lines.append("\n<i>ملاحظة: نتائج سجل المحرك منفصلة عن PnL حساب المنصة، ولا تمثل أرباحاً فعلية إلا إذا كانت الصفقة منفذة ومؤكدة من المنصة.</i>")
    return "\n".join(lines)

def analytics_cal_text():
    cal = get_future_cal()
    curve = cal.calibration_curve(window=200)
    lines = ["📊 <b>Calibration / Shadow Learning</b>"]
    if curve:
        lines.append("\n<b>المعايرة القديمة (Future Calibration)</b>")
        for b in sorted(curve):
            d = curve[b]
            emoji = "✅" if abs(d["delta"]) < 5 else ("⚠️" if abs(d["delta"]) < 15 else "❌")
            lines.append(f"◈ {b}-{b+10}%: <b>{d['wr']:.1f}%</b> (متوقع {d['expected']}%) {emoji} [{d['samples']} عينة]")
    try:
        shadow = get_otc_engine().db.signal_observation_summary(days=30)
    except Exception as exc:
        print(f"[OTC-SHADOW-CAL-ERR] {type(exc).__name__}: {exc}")
        shadow = {}
    if shadow and shadow.get("samples", 0):
        lines.append("\n<b>نتائج إشارات OTC التجريبية — آخر 30 يوم</b>")
        acc = shadow.get("accuracy")
        acc_txt = f"{acc:.1f}%" if isinstance(acc, (int, float)) else "بانتظار نتائج كافية"
        lines.append(f"◈ WIN: {shadow['wins']} | LOSS: {shadow['losses']} | TIE: {shadow['ties']}")
        lines.append(f"◈ الدقة: <b>{acc_txt}</b> | محسومة: {shadow['decided']} | معلّقة: {shadow['pending']} | بلا بيانات: {shadow['no_data']}")
        lines.append("◈ <i>هذه نتائج محاكاة للإشارات وليست أرباحاً أو صفقات منفذة.</i>")
    else:
        lines.append("\n◈ لا توجد إشارات تجريبية محفوظة بعد. فعّل OTC_SHADOW_MODE=1 لجمع النتائج دون تنفيذ صفقات.")
    if not curve and not (shadow and shadow.get("samples", 0)):
        lines.append("◈ لا توجد بيانات معايرة كافية حتى الآن.")
    return "\n".join(lines)

def analytics_hours_text():
    store = CandleStore()
    def _op():
        return store.conn.execute("""
            SELECT CAST(strftime('%H', datetime(opened_ts, 'unixepoch')) AS INTEGER) as hr,
                   COUNT(*), SUM(CASE WHEN result='WIN' THEN 1 ELSE 0 END) as w
            FROM trades WHERE result IN ('WIN','LOSS')
            GROUP BY hr ORDER BY hr
        """).fetchall()
    rows = store._exec_retry(_op, "HOURS") or []
    if not rows: return "📊 <b>أداء الساعات — لا بيانات</b>"
    breakeven = 100.0 / (1.0 + PAYOUT_PCT / 100.0)
    lines = [f"📊 <b>أداء الساعات (التعادل {breakeven:.1f}%)</b>"]
    for hr, n, w in rows:
        if n < 3: continue
        wr = w / n * 100
        emoji = "✅" if wr >= breakeven + 5 else ("❌" if wr < breakeven - 5 else "⚠️")
        lines.append(f"◈ {hr:02d} UTC: <b>{wr:.1f}%</b> ({w}/{n}) {emoji}")
    return "\n".join(lines)

def analytics_strat_text():
    store = CandleStore()
    def _op():
        return store.conn.execute("""
            SELECT CASE WHEN reason IN ('ichi','ma','mtf') THEN reason ELSE 'multi' END as strat,
                   COUNT(*), SUM(CASE WHEN result='WIN' THEN 1 ELSE 0 END) as w
            FROM trades WHERE result IN ('WIN','LOSS')
            GROUP BY strat
        """).fetchall()
    rows = store._exec_retry(_op, "STRAT-COMP") or []
    if not rows: return "📊 <b>مقارنة الاستراتيجيات — لا بيانات</b>"
    breakeven = 100.0 / (1.0 + PAYOUT_PCT / 100.0)
    lines = [f"📊 <b>مقارنة الاستراتيجيات (التعادل {breakeven:.1f}%)</b>"]
    for strat, n, w in rows:
        wr = w / n * 100 if n else 0
        ev = wr - breakeven
        emoji = "✅" if ev > 0 else "❌"
        lines.append(f"◈ <b>{h(strat)}:</b> {wr:.1f}% EV:{ev:+.1f}% {emoji} ({w}/{n})")
    return "\n".join(lines)

def analytics_streaks_text():
    store = CandleStore()
    def _op():
        return [r[0] for r in store.conn.execute(
            "SELECT result FROM trades WHERE result IN ('WIN','LOSS') ORDER BY id").fetchall()]
    results = store._exec_retry(_op, "STREAKS") or []
    if not results: return "📊 <b>الخسائر المتتالية — لا بيانات</b>"
    max_loss = max_win = cur_l = cur_w = 0
    for r in results:
        if r == "LOSS": cur_l += 1; cur_w = 0; max_loss = max(max_loss, cur_l)
        else: cur_w += 1; cur_l = 0; max_win = max(max_win, cur_w)
    return (f"📊 <b>تحليل السلاسل</b>\n"
            f"◈ <b>أطول سلسلة خسائر:</b> <code>{max_loss}</code>\n"
            f"◈ <b>أطول سلسلة أرباح:</b> <code>{max_win}</code>\n"
            f"◈ <b>الحد الحالي:</b> <code>{MAX_CONSECUTIVE_LOSSES}</code>")
# ============================================================
# Part 6: Callbacks, WebSocket Engine, Analytics, Web, Main
# ============================================================

import asyncio, hmac, json, os, re, secrets, time
from datetime import datetime, timezone
from aiohttp import web
from telegram import Update
from telegram.ext import Application, CallbackQueryHandler, CommandHandler, ContextTypes, MessageHandler, TypeHandler, filters

WEB_PORT = int(os.getenv("SERVER_PORT") or os.getenv("PORT") or "8080")
WEB_PASSWORD = os.getenv("WEB_PASSWORD") or secrets.token_urlsafe(9)
WEB_TOKEN = secrets.token_urlsafe(32)
WEB_FAILS = {"n": 0, "until": 0.0}
_TICK_RE_2 = re.compile(rb'\[\s*"([^"]+)"\s*,\s*(\d+(?:\.\d+)?)\s*\]')
_TICK_RE_3 = re.compile(rb'\[\s*"([^"]+)"\s*,\s*(\d+(?:\.\d+)?)\s*,\s*(\d+(?:\.\d+)?)\s*\]')

PAGE = """<!doctype html><html lang="ar" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>OTC Pulse</title><style>
:root{--bg:#08222b;--panel:#0e303b;--line:#1d4a57;--text:#e8f4f2;--dim:#8fb3b5;--up:#3ddc97;--down:#ff6b6b}
*{box-sizing:border-box;margin:0}body{background:var(--bg);color:var(--text);font:15px/1.7 Tahoma,sans-serif}
main{max-width:900px;margin:auto;padding:16px}header{display:flex;justify-content:space-between;border-bottom:1px solid var(--line);padding-bottom:10px}
#balance{font-size:40px;direction:ltr;text-align:right;margin:16px 0 0}.dim{color:var(--dim)}.row{display:flex;flex-wrap:wrap;gap:8px;margin:12px 0}
button,input,select{font:inherit;padding:8px 14px;border-radius:6px;border:1px solid var(--line);background:var(--panel);color:var(--text)}
button{cursor:pointer}button.on{border-color:var(--up);color:var(--up)}canvas{width:100%;height:240px;background:var(--panel);border-radius:8px}
.scroll{overflow-x:auto}table{width:100%;border-collapse:collapse}td,th{padding:7px;border-bottom:1px solid var(--line);text-align:right;white-space:nowrap}
#login{max-width:320px;margin:20vh auto;display:grid;gap:10px}[hidden]{display:none!important}
</style></head><body>
<div id="login" hidden><h2>الدخول</h2><input id="pw" type="password" placeholder="كلمة المرور"><button id="go">دخول</button><p id="err" role="alert"></p></div>
<main id="app" hidden><header><strong>OTC Pulse</strong><span id="conn"></span></header>
<p id="balance"></p><p class="dim" id="mode"></p><div class="row"><button id="auto"></button></div>
<h3>الاستراتيجيات</h3><div id="strategies"></div><p id="stats"></p>
<h3>الأزواج</h3><div class="row" id="pairs"></div><h3>الرسم البياني</h3><div class="row"><select id="view"></select></div><canvas id="chart"></canvas>
<h3>آخر الصفقات</h3><div class="scroll"><table><thead><tr><th>الوقت</th><th>الزوج</th><th>الاتجاه</th><th>المبلغ</th><th>النتيجة</th></tr></thead><tbody id="trades"></tbody></table></div>
<h3>تحديث الجلسة</h3><div class="row"><input id="ses" type="password" placeholder="الجلسة الجديدة"><button id="save">حفظ</button></div></main>
<script>
const $=id=>document.getElementById(id);let ready=false,busy=false;
const el=(t,x)=>{const e=document.createElement(t);e.textContent=x;return e};
const post=(u,d)=>fetch(u,{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(d)});
function draw(rows){const c=$("chart"),w=c.width=c.clientWidth,h=c.height=240,g=c.getContext("2d");g.clearRect(0,0,w,h);
if(!rows.length){g.fillStyle="#8fb3b5";g.fillText("بانتظار الشموع",w/2,h/2);return}
const hi=Math.max(...rows.map(r=>r[2])),lo=Math.min(...rows.map(r=>r[3])),y=v=>10+(hi-v)/((hi-lo)||1)*(h-20),s=w/60;
rows.forEach((r,i)=>{const x=i*s+s/2;g.strokeStyle=g.fillStyle=r[4]>=r[1]?"#3ddc97":"#ff6b6b";g.beginPath();g.moveTo(x,y(r[2]));g.lineTo(x,y(r[3]));g.stroke();
g.fillRect(x-s*.35,y(Math.max(r[1],r[4])),s*.7,Math.max(1,Math.abs(y(r[1])-y(r[4]))))})}
async function load(){if(busy)return;busy=true;try{
const res=await fetch("/api/state?symbol="+encodeURIComponent($("view").value||""));
if(res.status==401){$("app").hidden=true;$("login").hidden=false;return}
const d=await res.json();$("login").hidden=true;$("app").hidden=false;
$("conn").textContent=d.connected?"🟢 متصل":"🔴 غير متصل";
$("balance").textContent=d.balance==null?"—":"$"+d.balance.toLocaleString("en");
$("mode").textContent=(d.demo?"تجريبي":"حقيقي")+(d.locked?" — مقفل":"");
$("auto").textContent=d.auto?"إيقاف التلقائي":"تشغيل التلقائي";$("auto").className=d.auto?"on":"";
const t=d.stats;$("stats").textContent=`WR ${t.win_rate.toFixed(1)}% (${t.decided}) | BE ${d.breakeven}%`;
$("strategies").replaceChildren(...d.strategies.map(x=>{const r=el("div","");r.className="row";const b=el("button",x.on?"تعطيل":"تفعيل");
b.className=x.on?"on":"";b.onclick=()=>act({strategy:x.key});r.append(b,el("span",x.name+" — "+x.stats));return r}));
if(!ready){d.symbols.forEach(x=>$("view").add(new Option(x,x)));ready=true}
$("pairs").replaceChildren(...d.symbols.map(x=>{const b=el("button",x);b.className=d.pairs.includes(x)?"on":"";b.onclick=()=>act({pair:x});return b}));
$("trades").replaceChildren(...d.trades.map(r=>{const tr=el("tr","");
[new Date(r[5]*1000).toLocaleTimeString("en-GB"),r[1],r[2],r[3],r[4]].forEach(v=>tr.append(el("td",v)));return tr}));
draw(d.candles)}catch(e){$("conn").textContent="تعذر الوصول"}finally{busy=false}}
async function act(d){await post("/api/action",d);await load()}
$("auto").onclick=()=>act({toggle:true});$("view").onchange=load;
$("save").onclick=()=>{if($("ses").value){act({session:$("ses").value});$("ses").value=""}};
$("go").onclick=async()=>{const r=await post("/api/login",{password:$("pw").value});if(r.ok)load();else $("err").textContent="كلمة المرور خاطئة"};
setTimeout(()=>{load();setInterval(()=>{if(!$("app").hidden)load()},3000)},500);
</script></body></html>"""

def reset_backtest_records() -> bool:
    store = CandleStore()
    ok = bool(store._exec_retry(lambda: (store.conn.execute("DELETE FROM future_candles"), store.conn.commit(), True)[-1], "RESET-BT"))
    with _BT_LOCK: BT_REASONS.clear()
    return ok

def _exec_table(store, sql, args=()):
    def _op():
        store.conn.execute("CREATE TABLE IF NOT EXISTS exec_log (req TEXT PRIMARY KEY, delay REAL, signal_price REAL, server_price REAL, side TEXT)")
        rows = store.conn.execute(sql, args).fetchall(); store.conn.commit(); return rows
    return store._exec_retry(_op, "EXEC-LOG") or []

def log_execution(req, info, server_price) -> None:
    if isinstance(server_price, (int, float)):
        _exec_table(CandleStore(), "INSERT OR REPLACE INTO exec_log VALUES (?,?,?,?,?)",
                    (req, float(info.get("ack_delay", 0.0)), float(info["entry_price"]), float(server_price), str(info["side"]).upper()))

def execution_report() -> str:
    rows = _exec_table(CandleStore(), "SELECT delay, signal_price, server_price, side FROM exec_log")
    if not rows: return "لا بيانات بعد"
    w = b = 0
    for _, sig, srv, side in rows:
        if side == "CALL": w += srv > sig; b += srv < sig
        elif side == "PUT": w += srv < sig; b += srv > sig
    return f"{len(rows)} صفقة | تأخير {sum(x[0] for x in rows)/len(rows):.2f}s | أسوأ {w} / أفضل {b}"

def _reset_ws_state(pair_states=None, clear_ws=True):
    STATE.connected = False
    if clear_ws: STATE.ws = None
    STATE.pending_entry = None
    STATE.awaiting_ack_trades.clear()
    STATE._history_loaded_once = False  # compatibility; new logic uses explicit history state
    now = time.time()
    if STATE.connection_health.get("down_since") is None:
        STATE.connection_health["down_since"] = now
        STATE.connection_health["last_disconnect_ts"] = now
    if pair_states is not None: pair_states.clear()

def _match_closed_trade(ev_id):
    if ev_id in STATE.pending_trades and not STATE.pending_trades[ev_id].get("done"): return ev_id
    for req_id, info in STATE.pending_trades.items():
        if not info.get("done") and info.get("server_id") and str(info["server_id"]) == ev_id: return req_id
    return None

def _apply_acc_info(acc_info):
    if not acc_info: return
    if acc_info.get("uid"): STATE.account_uid = acc_info["uid"]
    if isinstance(acc_info.get("balance"), (int, float)): STATE.account_balance = float(acc_info["balance"])
    if "is_demo" in acc_info: STATE.account_is_demo = int(acc_info["is_demo"])

async def on_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    data, app = q.data or "", context.application
    await safe_delete_message(query=q)
    fresh = lambda txt, kb=None: send_fresh(app, CHAT_ID, txt, reply_markup=kb)
    card = lambda k, txt, kb=None: send_card(app, CHAT_ID, k, txt, reply_markup=kb)

    if data == "back_main":
        STATE.awaiting_welcome_media = None
        await card("welcome", welcome_banner(q.from_user), build_main_keyboard()); return
    simple_fresh = {
        "admin_panel": (admin_panel_text, build_admin_keyboard),
        "system_settings": (system_settings_text, build_system_settings_keyboard),
        "backtest_settings": (backtest_settings_text, build_backtest_settings_keyboard),
        "backtest_menu": (backtest_settings_text, build_backtest_settings_keyboard),
        "session_settings": (session_settings_text, build_session_settings_keyboard),
        "restart_confirm": (restart_confirm_text, build_restart_confirm_keyboard),
        "analytics_pnl": (analytics_pnl_text, build_analytics_keyboard),
        "analytics_cal": (analytics_cal_text, build_analytics_keyboard),
        "analytics_hours": (analytics_hours_text, build_analytics_keyboard),
        "analytics_strat": (analytics_strat_text, build_analytics_keyboard),
        "analytics_streaks": (analytics_streaks_text, build_analytics_keyboard),
    }
    if data in simple_fresh:
        tf, kf = simple_fresh[data]; await fresh(tf(), kf()); return
    if data == "media_settings":
        STATE.awaiting_welcome_media = None; await fresh(media_settings_text(), build_media_settings_keyboard()); return
    if data.startswith("media_card|"):
        k = data.split("|", 1)[1]; await fresh(card_media_text(k), build_card_media_keyboard(k)); return
    if data.startswith("media_upload|"):
        p = data.split("|", 2)
        if len(p) == 3:
            STATE.awaiting_welcome_media = {"card": p[1], "type": p[2]}
            await fresh(upload_media_prompt_text(p[1], p[2]), build_upload_cancel_keyboard())
        return
    if data.startswith("media_preview|"):
        k = data.split("|", 1)[1]; m = get_card_media(k)
        if m:
            cap = f"👁 <b>معاينة وسائط {h(WELCOME_MEDIA_CARDS.get(k, {}).get('name', k))}</b>"
            try:
                fn = {"photo": app.bot.send_photo, "video": app.bot.send_video, "gif": app.bot.send_animation}.get(m.get("type"))
                if fn: await fn(chat_id=CHAT_ID, **{("animation" if m.get("type")=="gif" else m.get("type")): m.get("file_id")}, caption=cap, parse_mode="HTML")
            except Exception as exc: print(f"[MEDIA-PREVIEW-ERR] {exc}")
        await fresh(card_media_text(k), build_card_media_keyboard(k)); return
    if data.startswith("media_delete|"):
        k = data.split("|", 1)[1]; delete_card_media(k); await fresh("🗑 <b>تم حذف الوسائط</b>", build_card_media_keyboard(k)); return
    if data == "update_session_prompt":
        await fresh("🔑 <b>تحديث الجلسة</b>\n<code>/update_session &lt;session_value&gt;</code>", build_session_settings_keyboard()); return
    if data == "restart_do":
        await fresh("🔔 <b>جاري إعادة تشغيل المحرك...</b>", build_notice_keyboard())
        if STATE.ws:
            try: await STATE.ws.close()
            except Exception: pass
        return
    menus = {
        "chart_menu": (f"🔔 <b>الرسم البياني</b>\n◈ <code>{h(STATE.selected_symbol)}</code>", build_chart_keyboard),
        "account_menu": (f"🔔 <b>الحساب</b>\n◈ {account_summary_line()}", build_account_keyboard),
        "settings_menu": (f"🔔 <b>الإعدادات</b>\n◈ <code>{h(STATE.selected_symbol)}</code>", build_settings_keyboard),
        "analytics_menu": (f"📊 <b>التحليلات</b>\n◈ {account_summary_line()}", build_analytics_keyboard),
    }
    if data in menus:
        t, kb = menus[data]; await fresh(t, kb()); return
    if data == "reset_trades":
        reset_trade_counters()
        lock = "\n◈ 🔒 قفل الخسارة ما زال فعالاً (/reset_lock)." if is_account_locked() else ""
        await fresh("✅ <b>تم تصفير عدّاد الصفقات وبوابة EV.</b>\n◈ سجل الصفقات محفوظ." + lock, build_notice_keyboard()); return
    if data.startswith("mtf|"):
        await fresh("🧪 <b>محرك OTC الجديد</b>\nاختبار Walk-Forward عبر tools/replay.py باستخدام CSV حقيقي. تم تعطيل تحليل MTF القديم.", build_strategy_keyboard()); return
    if data == "strategies" or data.startswith("strat|"):
        if data.startswith("strat|"): toggle_strategy(data.split("|", 1)[1])
        await fresh("🎯 <b>الاستراتيجيات</b>\n" + "\n".join(f"◈ {h(n)}: <code>{strategy_stats(k)}</code>" for k, n in STRATEGIES.items()), build_strategy_keyboard()); return
    if data == "pairs_menu":
        lines = [f"◈ <code>{h(p)}</code>: <code>{f'{pv:.0f}%' if isinstance(pv:=get_asset_payout(p), (int, float)) else '—'}</code>" for p in SYMBOLS]
        await fresh(f"🔔 <b>اختيار الزوج</b>\n◈ <code>{h(STATE.selected_symbol)}</code>\n" + "\n".join(lines), build_pairs_keyboard()); return
    if data.startswith("select_pair|"):
        STATE.selected_symbol = data.split("|", 1)[1].strip(); sw = ""
        pay = get_asset_payout(STATE.selected_symbol)
        if MIN_PAYOUT_PCT > 0 and pay is not None and pay < MIN_PAYOUT_PCT:
            now = time.time(); fs = STATE.payout_low_first_seen.setdefault(STATE.selected_symbol, now)
            if AUTO_SWITCH_PAIR_ENABLED and ((now - fs) >= PAYOUT_LOW_PERSIST_SEC or pay <= MIN_PAYOUT_PCT - PAYOUT_HYSTERESIS_PCT):
                best, bestp = pick_best_payout_symbol(exclude=STATE.selected_symbol)
                if best:
                    old = STATE.selected_symbol; STATE.selected_symbol = best; STATE.payout_low_first_seen.pop(old, None)
                    sw = f"\n🔄 <code>{h(old)}</code> ({pay:.0f}%) → <code>{h(best)}</code> ({bestp:.0f}%)"
        else: STATE.payout_low_first_seen.pop(STATE.selected_symbol, None)
        if STATE.ws and STATE.connected: asyncio.create_task(sync_active_symbol(STATE.ws, STATE.selected_symbol))
        await fresh(f"🔔 <b>الزوج النشط:</b> <code>{h(STATE.selected_symbol)}</code> | <b>المدة:</b> <code>{TRADE_DURATION_SEC}s</code>{sw}", build_notice_keyboard()); return
    if data == "analyze_selected_pair":
        await _request_signal_now(app, force=True, target_symbol=STATE.selected_symbol); return
    if data == "future_now":
        await _request_signal_now(app, force=True, target_symbol=STATE.selected_symbol); return
    for k, fn in [("account_info", lambda: account_info_text(q.from_user)), ("status", status_text), ("stats", stats_text)]:
        if data == k: await card(k, fn(), build_notice_keyboard()); return
    if data in ("backtest_now", "ablation_now", "mtf|report", "mtf|backtest"):
        await fresh("🧪 <b>اختبار المحرك الجديد</b>\nشغّل tools/replay.py على ملف CSV حقيقي لشموع OTC لعرض النتائج. لم يعد الاختبار القديم يُستخدم لاتخاذ قرارات التداول.", build_notice_keyboard()); return
    if data == "single_model_now":
        await fresh("ℹ️ تم استبدال نموذج التحليل القديم بمحرك OTC واحد. استخدم /signal لعرض القرار الحالي.", build_notice_keyboard()); return
    if data == "strat_backtest_now":
        await fresh("🧪 شغّل tools/replay.py على ملف CSV حقيقي لشموع OTC لإجراء Walk-Forward ومقارنة Loss-Zone Memory.", build_notice_keyboard()); return
    if data == "reset_backtest":
        await fresh("✅ <b>تم المسح.</b>" if reset_backtest_records() else "⚠️ <b>تعذر المسح.</b>", build_notice_keyboard()); return
    if data == "toggle_auto_trade":
        if is_account_locked():
            await fresh("🔒 <b>الحساب مقفل.</b> استخدم <code>/reset_lock</code>", build_notice_keyboard()); return
        STATE.auto_trade_enabled = not STATE.auto_trade_enabled
        await fresh(f"🔔 <b>التنفيذ التلقائي:</b> {'🟢 مفعل' if STATE.auto_trade_enabled else '🔴 متوقف'}\n◈ {account_summary_line()}", build_notice_keyboard()); return
    if data == "patterns_now":
        result = await asyncio.to_thread(evaluate_otc_signal, STATE.selected_symbol, CandleStore())
        pats = result.get("pattern") or "لا يوجد نمط مؤكد"
        await fresh(f"🔔 <b>أنماط محرك OTC</b>\n◈ <code>{h(pats)}</code>\n◈ <code>{h(result.get('signal','NO_TRADE'))}</code>", build_notice_keyboard()); return
    if data == "history_all":
        mid = await fresh("🔔 <b>جاري جلب التاريخ...</b>", build_notice_keyboard())
        if STATE.ws: asyncio.create_task(request_history_for_all(STATE.ws, notify_app=app, notify_chat=CHAT_ID, notify_msg_id=mid))
        else: await tg_edit_text(app, CHAT_ID, mid, "🔔 <b>غير متصل</b>", reply_markup=build_notice_keyboard())
        return
    if data.startswith("last5|"):
        sym = data.split("|", 1)[1]; rows = CandleStore().load_last_candles(sym, 5, period=CONFIG["timeframe_sec"])
        lines = [f"◈ <code>{datetime.fromtimestamp(r[0], tz=TZ_DISPLAY).strftime('%H:%M:%S')}</code> C:<code>{r[4]:.5f}</code>" for r in rows]
        await fresh("\n".join(lines) if rows else "🔔 <b>لا توجد شموع</b>", build_notice_keyboard()); return
    if data.startswith("entry|"):
        p = data.split("|", 2)
        if len(p) < 3: return
        _, sym, side = p
        if OTC_SHADOW_MODE:
            await fresh("👁 <b>Shadow Mode فعال: المقارنة صامتة ولا تُرسل أي صفقات.</b>", build_notice_keyboard()); return
        if not sym.endswith("_otc") or side not in ("CALL", "PUT"):
            await fresh("⛔ <b>يسمح هذا المحرك بأصول OTC فقط.</b>", build_notice_keyboard()); return
        if not (STATE.ws and STATE.connected): await fresh("🔴 <b>غير متصل</b>", build_notice_keyboard()); return
        tick = STATE.last_ticks_by_symbol.get(sym) or STATE.last_tick
        if not tick: await fresh("⚠️ <b>لا سعر متاح</b>", build_notice_keyboard()); return
        result = await asyncio.to_thread(evaluate_otc_signal, sym, CandleStore())
        if result.get("signal") != side:
            await fresh("⛔ <b>الإشارة لم تعد صالحة حسب آخر شمعة مغلقة.</b>", build_notice_keyboard()); return
        zone = result.get("entry_zone") or {}
        if zone and not (float(zone["low"]) <= float(tick.price) <= float(zone["high"])):
            await fresh("⛔ <b>السعر خرج من منطقة الدخول.</b>", build_notice_keyboard()); return
        duration = int(result.get("expiry_candles", OTC_EXPIRY_CANDLES)) * 60
        ok, req = await send_open_order(STATE.ws, sym, side, TRADE_AMOUNT, duration, IS_DEMO)
        if not ok: await fresh(f"⚠️ <b>فشل:</b> <code>{h(req)}</code>", build_notice_keyboard()); return
        meta = {"symbol": sym, "side": side, "amount": TRADE_AMOUNT, "duration_sec": duration, "is_demo": IS_DEMO,
                "entry_price": float(tick.price), "opened_ts": time.time(), "confidence": float(result.get("confidence",0))*100,
                "agreement": 0, "regime": result.get("regime", "UNKNOWN"), "reason": "otc_engine_manual",
                "engine_signal": result}
        if REQUIRE_SERVER_DEAL_CONFIRM:
            STATE.awaiting_ack_trades[str(req)] = meta; asyncio.create_task(maybe_timeout_ack(str(req), 15.0))
        else: await confirm_and_open_trade(app, CHAT_ID, str(req), meta, server_confirmed=False)
        return
    if data.startswith("skip|"):
        _, sym, side = data.split("|", 2)
        await fresh(f"🔔 <b>تجاهل الإشارة:</b> <code>{h(sym)}</code> <b>{h(side)}</b>", build_notice_keyboard())

def parse_binary_update_stream_list(payload, target_symbols):
    if not payload: return []
    txt = payload.decode("utf-8", errors="ignore")
    if txt and (ticks := parse_price_payload(txt, target_symbols)):
        return ticks if isinstance(ticks, list) else [ticks]
    syms = [target_symbols] if isinstance(target_symbols, str) else list(target_symbols)
    allowed = {_norm_sym(s): s for s in syms}
    out, now_ts = [], datetime.now(timezone.utc).timestamp()
    try:
        for m in _TICK_RE_2.finditer(payload):
            if s := allowed.get(_norm_sym(m.group(1).decode("utf-8", errors="ignore"))):
                out.append(Tick(s, float(m.group(2)), now_ts))
        for m in _TICK_RE_3.finditer(payload):
            if s := allowed.get(_norm_sym(m.group(1).decode("utf-8", errors="ignore"))):
                a, b = float(m.group(2)), float(m.group(3))
                if _looks_like_ts(a) and _looks_like_price(b): out.append(Tick(s, b, _normalize_ts(a)))
                elif _looks_like_price(a) and _looks_like_ts(b): out.append(Tick(s, a, _normalize_ts(b)))
    except Exception: pass
    return out

def record_payouts_from_assets(raw) -> None:
    data = extract_json_from_frame(raw)
    if not isinstance(data, list): return
    found = {}
    for row in data:
        if isinstance(row, list) and len(row) > 5 and row[1] in SYMBOLS and isinstance(row[5], (int, float)):
            p = float(row[5]) * (100 if 0 < float(row[5]) <= 1 else 1)
            if 1 < p <= 100:
                if get_asset_payout(row[1]) != p: found[row[1]] = p
                record_asset_payout(row[1], p)
    if found: print(f"[PAYOUT] {found}")

async def process_tick(tick, ws, app, chat_id, store, pair_states, state):
    STATE.total_ticks += 1; STATE.last_tick = tick; STATE.last_ticks_by_symbol[tick.symbol] = tick
    STATE.last_tick_mono = time.monotonic()
    push_tick_buffer(tick.symbol, tick.ts, tick.price); store.save_tick(tick)
    await try_confirm_pending_entry(ws, tick, app, chat_id)
    st = pair_states.setdefault(tick.symbol, {"current_bucket": None, "open": 0.0, "high": 0.0, "low": 0.0, "close": 0.0, "ticks": 0})
    bucket = int(tick.ts // CONFIG["timeframe_sec"]) * CONFIG["timeframe_sec"]
    if st["current_bucket"] is None:
        st.update(current_bucket=bucket, open=tick.price, high=tick.price, low=tick.price, close=tick.price, ticks=1); return
    if bucket == st["current_bucket"]:
        st.update(high=max(st["high"], tick.price), low=min(st["low"], tick.price), close=tick.price, ticks=st["ticks"] + 1); return
    store.save_candle(tick.symbol, st["current_bucket"], st["open"], st["high"], st["low"], st["close"], st["ticks"], period=CONFIG["timeframe_sec"])
    try:
        shadow_settled = get_otc_engine().db.settle_signal_observations(
            tick.symbol, st["current_bucket"], st["close"])
        if shadow_settled.get("settled") or shadow_settled.get("skipped"):
            print(f"[OTC-SHADOW-SETTLE] symbol={tick.symbol} settled={shadow_settled['settled']} no_data={shadow_settled['skipped']}")
    except Exception as shadow_settle_exc:
        print(f"[OTC-SHADOW-SETTLE-ERR] {type(shadow_settle_exc).__name__}: {shadow_settle_exc}")
    today = datetime.now(TZ_DISPLAY).strftime("%Y-%m-%d")
    if STATE.daily_trades_date != today: STATE.daily_trades_date, STATE.daily_trades = today, 0
    # The new engine is evaluated exactly once per newly closed 1m candle.
    if (tick.symbol.endswith("_otc") and (OTC_SHADOW_MODE or
            (STATE.auto_trade_enabled and tick.symbol in STATE.trade_pairs
             and time.time() >= STATE.cooldown_until_ts and not is_account_locked() and STATE.pending_entry is None
             and (time.time() - STATE.last_trade_ts) >= MIN_SECONDS_BETWEEN_TRADES
             and STATE.daily_trades < MAX_DAILY_TRADES))):
        try:
            result = await asyncio.to_thread(evaluate_otc_signal, tick.symbol, store)
            if OTC_SHADOW_MODE:
                try:
                    if result.get("signal") in ("CALL", "PUT"):
                        zone = result.get("entry_zone") or {}
                        recorded = get_otc_engine().db.record_signal_observation(
                            asset=tick.symbol, signal=result["signal"],
                            entry_price=zone.get("reference"),
                            expiry_candles=result.get("expiry_candles", OTC_EXPIRY_CANDLES),
                            confidence=float(result.get("confidence", 0))*100,
                            regime=result.get("regime", "UNKNOWN"), pattern=result.get("pattern"),
                            features=result.get("features", {}), atr=result.get("atr", 0),
                            payout=result.get("payout_pct", 0), signal_ts=result.get("closed_candle_ts"))
                        if recorded:
                            print(f"[OTC-SHADOW-OBS] saved symbol={tick.symbol} side={result['signal']} expiry={result.get('expiry_candles', OTC_EXPIRY_CANDLES)}")
                    lo, lh, ll, lc = store.load_full_ohlc(tick.symbol, 250, period=60)
                    legacy_side, _legacy_meta = evaluate_auto_trade_signal(lo, lh, ll, lc, tick.symbol)
                    get_otc_engine().db.record_shadow(tick.ts, tick.symbol, result.get("signal", "NO_TRADE"), legacy_side or "NO_TRADE")
                except Exception as shadow_exc:
                    print(f"[OTC-SHADOW-ERR] {type(shadow_exc).__name__}: {shadow_exc}")
            if not OTC_SHADOW_MODE and STATE.auto_trade_enabled and result.get("signal") in ("CALL", "PUT"):
                side = result["signal"]
                entry = float(tick.price)
                zone = result.get("entry_zone") or {}
                # Never enter outside the calculated closed-candle entry band.
                if zone and not (float(zone["low"]) <= entry <= float(zone["high"])):
                    print(f"[OTC-ENTRY-VETO] {tick.symbol}: live price outside entry zone")
                else:
                    if MCE_ENABLED:
                        atr_value = float(result.get("atr") or 0)
                        if atr_value <= 0:
                            print(f"[MCE-VETO] symbol={tick.symbol} reason=atr_unavailable")
                        else:
                            STATE.pending_entry = {"symbol": tick.symbol, "side": side, "entry_price": entry,
                                                   "created_at": time.time(), "atr": atr_value,
                                                   "engine_signal": result}
                            print(f"[MCE-PENDING] symbol={tick.symbol} side={side} window={MCE_WINDOW_SEC:.1f}s")
                    else:
                        duration = int(result.get("expiry_candles", OTC_EXPIRY_CANDLES)) * 60
                        ok, req_info = await send_open_order(ws, tick.symbol, side, TRADE_AMOUNT, duration, IS_DEMO)
                        if ok:
                            req_str = str(req_info).strip(); STATE.last_trade_ts = time.time(); STATE.daily_trades += 1
                            meta = {"symbol": tick.symbol, "side": side, "amount": TRADE_AMOUNT, "duration_sec": duration,
                                    "is_demo": IS_DEMO, "entry_price": entry, "opened_ts": time.time(),
                                    "confidence": float(result["confidence"])*100, "agreement": 0,
                                    "regime": result.get("regime", "UNKNOWN"), "reason": "otc_engine",
                                    "engine_signal": result}
                            if REQUIRE_SERVER_DEAL_CONFIRM:
                                STATE.awaiting_ack_trades[req_str] = meta
                                asyncio.create_task(maybe_timeout_ack(req_str, 15.0))
                            else:
                                await confirm_and_open_trade(app, chat_id, req_str, meta, server_confirmed=False)
        except Exception as exc:
            print(f"[OTC-ENGINE-ERR] {type(exc).__name__}: {exc}")
    st.update(current_bucket=bucket, open=tick.price, high=tick.price, low=tick.price, close=tick.price, ticks=1)

async def run_signal_engine(ws_url, symbol, app, chat_id):
    store, pair_states, backoff = CandleStore(), {}, 2
    awaiting = {k: 0.0 for k in ("stream", "assets", "history", "balance", "closed", "opened", "ack")}
    mark = lambda k: awaiting.__setitem__(k, time.time())
    clear = lambda k: awaiting.__setitem__(k, 0.0)
    active = lambda k: awaiting[k] > 0 and (time.time() - awaiting[k]) < AWAITING_STALE_SEC
    auth_payload = parse_json_compact(build_auth_json(), "AUTH")
    while True:
        history_task = None
        try:
            async with websockets.connect(ws_url, additional_headers=build_ws_headers(), ping_interval=25, ping_timeout=20,
                                          close_timeout=5, max_size=None, open_timeout=20) as ws:
                STATE.ws, STATE.connected, backoff = ws, True, 2
                STATE.last_message_mono = time.monotonic()
                STATE.connection_health["last_connected"] = time.time()
                prior_down_since = STATE.connection_health.get("down_since")
                if prior_down_since is not None:
                    STATE.connection_health["total_reconnect_time"] += max(0.0, time.time() - float(prior_down_since))
                STATE.connection_health["down_since"] = None
                STATE.connection_health["reconnect_backoff"] = 2
                auth_sent = subscribed = False
                last_status_mono = last_warn_mono = last_suspect_mono = time.monotonic()
                STATE.last_tick_mono = time.monotonic()
                try:
                    while True:
                        now = time.monotonic()
                        tick_silence = max(0.0, now - STATE.last_tick_mono)
                        message_silence = max(0.0, now - STATE.last_message_mono)
                        if subscribed and message_silence >= WS_DEAD_SEC:
                            raise StaleStreamError(f"No WebSocket messages for {WS_DEAD_SEC}s")
                        if subscribed and tick_silence >= WS_WARN_SEC and (now - last_warn_mono) >= 30.0:
                            print(f"[WARN] No ticks for {int(tick_silence)}s (last message {int(message_silence)}s ago; connection monitor remains active)")
                            last_warn_mono = now
                        if subscribed and message_silence >= WS_SUSPECT_SEC and (now - last_suspect_mono) >= 30.0:
                            print(f"[SUSPECT] No WebSocket messages for {int(message_silence)}s")
                            last_suspect_mono = now
                        if subscribed and (now - last_status_mono) >= 15:
                            print(f"[STATUS] ticks={STATE.total_ticks} silence_msg={int(message_silence)}s silence_tick={int(tick_silence)}s uid={STATE.account_uid} bal={STATE.account_balance}")
                            last_status_mono = now
                        try:
                            raw = await asyncio.wait_for(ws.recv(), timeout=5.0)
                        except asyncio.TimeoutError:
                            continue
                        txt = raw.decode("utf-8", errors="ignore") if isinstance(raw, bytes) else raw
                        # A Socket.IO disconnect frame is deliberately not counted as activity.
                        if not (isinstance(txt, str) and txt.startswith("41")):
                            STATE.last_message_mono = time.monotonic()
                        _ws_push_log("RECV", ws_url, "bin" if isinstance(raw, bytes) else "txt", txt[:1500])
                        if LOG_RAW_ORDER_FRAMES and STATE.order_trace_remaining > 0 and raw != "3":
                            print(f"[ORDER-TRACE] {txt[:300]}"); STATE.order_trace_remaining -= 1
                        capture_balance_dump(raw)
                        if isinstance(raw, bytes):
                            if active("balance"):
                                clear("balance"); _apply_acc_info(parse_account_info(raw)); await maybe_guard_balance(app, chat_id); continue
                            if active("ack"):
                                clear("ack"); d = extract_json_from_frame(raw)
                                obj = d if isinstance(d, dict) else (d[1] if isinstance(d, list) and len(d) >= 2 and isinstance(d[1], dict) else {})
                                req_v, deal_v = obj.get("requestId") or obj.get("request_id"), obj.get("dealId") or obj.get("deal_id") or obj.get("id")
                                key = str(req_v) if req_v and str(req_v) in STATE.awaiting_ack_trades else (next(iter(STATE.awaiting_ack_trades)) if deal_v and len(STATE.awaiting_ack_trades) == 1 else None)
                                if key:
                                    meta = STATE.awaiting_ack_trades.pop(key); meta["server_id"] = str(deal_v) if deal_v else key
                                    await confirm_and_open_trade(app, chat_id, key, meta)
                                continue
                            if active("closed"):
                                clear("closed")
                                for ev in parse_closed_deal_event(raw):
                                    if m := _match_closed_trade(ev["id"]):
                                        await finalize_trade_settlement(app, chat_id, m, ev["result"], ev.get("exit_price"), "WS", True, ev.get("profit"), ev.get("entry_price"), ev.get("payout_pct"))
                                continue
                            if active("opened"):
                                clear("opened"); continue
                            if active("history"):
                                if ph := parse_history_payload(raw, SYMBOLS, expected_period=CONFIG["timeframe_sec"]):
                                    clear("history"); per = ph.get("period") or CONFIG["timeframe_sec"]
                                    if ph["type"] == "candles":
                                        saved = store.save_history_candles(ph["symbol"], ph["timestamps"], ph["open"], ph["high"], ph["low"], ph["close"], period=per)
                                    else:
                                        saved = store.save_history_ticks_as_candles(ph["symbol"], ph["pairs"], per)
                                    if saved > 0:
                                        STATE._history_batch_saved += int(saved)
                                        STATE.last_history_received_ts = time.time()
                                        print(f"[HISTORY] saved={saved} batch_saved={STATE._history_batch_saved} symbol={ph['symbol']} period={per}")
                                    else:
                                        print(f"[HISTORY] parsed but saved=0 symbol={ph['symbol']} period={per}; batch decision deferred")
                                continue
                            if active("assets"):
                                clear("assets"); record_payouts_from_assets(raw); continue
                            clear("stream")
                            for t in parse_binary_update_stream_list(raw, SYMBOLS):
                                await process_tick(t, ws, app, chat_id, store, pair_states, STATE)
                            continue
                        if active("balance") and not raw.startswith("451-"):
                            clear("balance")
                        for prefix, k in [('451-["successupdateBalance"', "balance"), ('451-["updateClosedDeals"', "closed"),
                                          ('451-["updateOpenedDeals"', "opened"), ('451-["updateStream"', "stream"),
                                          ('451-["updateAssets"', "assets")]:
                            if raw.startswith(prefix): mark(k)
                        if "successopenOrder" in raw or "successOpenOrder" in raw: mark("ack")
                        if raw.startswith(('451-["loadHistoryPeriod', '451-["updateHistory')): mark("history")
                        _apply_acc_info(parse_account_info(raw)); await maybe_guard_balance(app, chat_id)
                        if rej := detect_order_rejection(txt):
                            STATE.awaiting_ack_trades.clear()
                            if time.time() - STATE.last_reject_notify_ts >= 15.0:
                                STATE.last_reject_notify_ts = time.time()
                                await tg_send_text(app, chat_id, f"🔔 <b>رفض تنفيذ</b>\n◈ <code>{h(rej)}</code>", reply_markup=build_notice_keyboard())
                        if (ack := detect_open_order_ack(txt)) and ack.get("deal_id"):
                            aid, did = ack.get("request_id"), ack.get("deal_id")
                            key = aid if aid in STATE.awaiting_ack_trades else (next(iter(STATE.awaiting_ack_trades)) if len(STATE.awaiting_ack_trades) == 1 else None)
                            if key:
                                meta = STATE.awaiting_ack_trades.pop(key); meta["server_id"] = did
                                await confirm_and_open_trade(app, chat_id, key, meta)
                        for ev in parse_closed_deal_event(raw):
                            if m := _match_closed_trade(ev["id"]):
                                await finalize_trade_settlement(app, chat_id, m, ev["result"], ev.get("exit_price"), "WS", True, ev.get("profit"), ev.get("entry_price"), ev.get("payout_pct"))
                        if raw == "2":
                            await ws.send("3"); continue
                        if raw.startswith("0"):
                            await ws.send("40"); continue
                        if raw.startswith("40") and not auth_sent and auth_payload:
                            await ws.send(f"42{auth_payload}"); auth_sent = True; continue
                        if raw.startswith('42["ps"'):
                            await ws.send('43["ps"]'); continue
                        if raw.startswith(('42["successauth"', '451-["successauth"')):
                            STATE.consecutive_41 = 0
                            if not subscribed:
                                for sym in SYMBOLS:
                                    await ws.send(f"42{json.dumps(['changeSymbol', {'asset': sym, 'period': CONFIG['timeframe_sec']}], separators=(',', ':'))}"); await asyncio.sleep(0.1)
                                    await ws.send(f"42{json.dumps(['subscribeSymbol', sym], separators=(',', ':'))}"); await asyncio.sleep(0.15)
                                subscribed = True
                                history_age = time.time() - STATE.last_history_received_ts if STATE.last_history_received_ts else float("inf")
                                if not STATE.last_history_success or history_age > 300:
                                    if STATE.history_retry_count >= 3 and STATE._history_retry_after_ts > time.time():
                                        retry = STATE._history_retry_task
                                        if retry is None or retry.done():
                                            STATE._history_retry_task = asyncio.create_task(
                                                _delayed_history_retry(ws), name="otc-history-delayed-retry")
                                    else:
                                        history_task = await _start_history_request(ws)
                            continue
                        if raw.startswith("41"):
                            raise FatalAuthError("41")
                        for t in (parse_price_payload(raw, SYMBOLS) or []):
                            await process_tick(t, ws, app, chat_id, store, pair_states, STATE)
                finally:
                    # Stop socket-bound tasks before clearing STATE.ws.
                    for task in (history_task, STATE._history_retry_task):
                        if task is not None and not task.done():
                            task.cancel()
                            await asyncio.gather(task, return_exceptions=True)
                    if STATE._history_task is history_task:
                        STATE._history_task = None
                        STATE._history_task_ws = None
                    STATE._history_retry_task = None
                    _reset_ws_state(pair_states)
        except FatalAuthError as exc:
            _reset_ws_state(pair_states)
            STATE.consecutive_41 += 1
            STATE.connection_health["fatal_auth"] += 1
            STATE.connection_health["last_disconnect_reason"] = f"fatal_auth: {exc}"
            delay = 300 if STATE.consecutive_41 >= 5 else 15
            STATE.connection_health["reconnect_backoff"] = delay
            print(f"[WS-DISCONNECT] reason=fatal_auth consecutive_41={STATE.consecutive_41} backoff={delay}s")
            await asyncio.sleep(delay)
        except Exception as exc:
            _reset_ws_state(pair_states)
            is_stale = isinstance(exc, StaleStreamError)
            STATE.connection_health["stale_errors" if is_stale else "reconnects"] += 1
            STATE.connection_health["last_disconnect_reason"] = f"{type(exc).__name__}: {exc}"
            STATE.connection_health["reconnect_backoff"] = backoff
            print(f"[WS-DISCONNECT] reason={'stale' if is_stale else 'error'} err={type(exc).__name__}: {exc} backoff={backoff}s")
            await asyncio.sleep(backoff)
            backoff = min(backoff * 2, 60)
            STATE.connection_health["reconnect_backoff"] = backoff


async def connection_monitor(app, chat_id, interval: float = 30.0):
    """Send one Telegram alert when the WebSocket has remained down for 2 minutes."""
    already_notified = False
    while True:
        try:
            await asyncio.sleep(interval)
            if STATE.connected:
                STATE.connection_health["down_since"] = None
                already_notified = False
                continue
            down_since = STATE.connection_health.get("down_since")
            if down_since is None:
                down_since = time.time()
                STATE.connection_health["down_since"] = down_since
            down_sec = time.time() - float(down_since)
            if down_sec > 120 and not already_notified:
                already_notified = True
                reason = STATE.connection_health.get("last_disconnect_reason") or "unknown"
                await send_fresh(app, chat_id,
                    f"⚠️ <b>تحذير: اتصال WebSocket منقطع</b>\n"
                    f"◈ <b>المدة:</b> <code>{int(down_sec)}s</code>\n"
                    f"◈ <b>السبب:</b> <code>{h(str(reason)[:300])}</code>\n"
                    f"◈ <b>إعادات الاتصال:</b> <code>{STATE.connection_health['reconnects']}</code>\n"
                    f"◈ <b>Backoff:</b> <code>{STATE.connection_health['reconnect_backoff']}s</code>",
                    reply_markup=build_notice_keyboard())
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            print(f"[CONN-MON-ERR] {type(exc).__name__}: {exc}")

async def payout_watcher(app, chat_id, interval: float = 20.0):
    while True:
        try:
            old, pay, now = STATE.selected_symbol, get_asset_payout(STATE.selected_symbol), time.time()
            if AUTO_SWITCH_PAIR_ENABLED and pay is not None and pay < MIN_PAYOUT_PCT:
                fs = STATE.payout_low_first_seen.setdefault(old, now)
                if (now - fs) >= PAYOUT_LOW_PERSIST_SEC or pay <= MIN_PAYOUT_PCT - PAYOUT_HYSTERESIS_PCT:
                    opts = [(p, x) for x in SYMBOLS if x in STATE.trade_pairs and x != old and isinstance(p := get_asset_payout(x), (int, float)) and p > 0]
                    if opts:
                        best_pay, best = max(opts)
                        if best_pay >= max(MIN_PAYOUT_PCT, AUTO_SWITCH_MIN_PAYOUT):
                            STATE.selected_symbol, STATE.pending_entry = best, None
                            STATE.payout_low_first_seen.pop(old, None); STATE.payout_low_notify_state = None
                            if STATE.ws and STATE.connected: await sync_active_symbol(STATE.ws, best)
                            await send_fresh(app, chat_id, f"🔄 <b>تبديل الزوج:</b> <code>{h(old)}</code> ({pay:.0f}%) → <code>{h(best)}</code> ({best_pay:.0f}%)")
            else:
                STATE.payout_low_first_seen.pop(old, None)
                if pay is not None and pay >= MIN_PAYOUT_PCT: STATE.payout_low_notify_state = None
        except Exception as exc: print(f"[PAYOUT-WATCH-ERR] {exc}")
        await asyncio.sleep(interval)

async def analytics_loop(app, chat_id):
    if STATE._analytics_started: return
    STATE._analytics_started = True
    breakeven = 100.0 / (1.0 + PAYOUT_PCT / 100.0)
    while True:
        try:
            await asyncio.sleep(ANALYTICS_INTERVAL_SEC)
            store = CandleStore()
            decided = [r for r in store.recent_trade_results(limit=50, strategy=STATE.strategy) if r in ("WIN", "LOSS")]
            if len(decided) >= 20:
                wr = sum(r == "WIN" for r in decided) / len(decided) * 100
                if wr < breakeven - 5 and STATE.auto_trade_enabled:
                    STATE.auto_trade_enabled = False
                    await send_fresh(app, chat_id, f"⚠️ <b>إيقاف تلقائي</b> | WR {wr:.1f}% &lt; BE {breakeven:.1f}%", reply_markup=build_notice_keyboard())
            if AUTO_BAN_ENABLED:
                banned = []
                for (sym, _), d in store.breakdown_by_symbol_and_side().items():
                    tot = d["W"] + d["L"]
                    if tot >= AUTO_BAN_MIN_SAMPLES and (d["W"] / tot * 100) < breakeven - AUTO_BAN_DROP_PCT and sym in STATE.trade_pairs and len(STATE.trade_pairs) > 1:
                        STATE.trade_pairs.discard(sym); banned.append(sym)
                if banned: await send_fresh(app, chat_id, f"🚫 <b>حظر تلقائي:</b> {h(', '.join(banned))}", reply_markup=build_notice_keyboard())
            if exp := store.expire_stale_pending_trades(max_age_sec=600): print(f"[ANALYTICS] expired {exp}")
        except Exception as exc: print(f"[ANALYTICS-ERR] {type(exc).__name__}: {exc}")

def _web_ok(req): return hmac.compare_digest(req.cookies.get("t", ""), WEB_TOKEN)
async def web_index(req): return web.Response(text=PAGE, content_type="text/html")

async def web_login(req):
    if time.time() < WEB_FAILS["until"]: return web.Response(status=429)
    try: data = await req.json()
    except Exception: return web.Response(status=400)
    if not hmac.compare_digest(str(data.get("password", "")).encode(), WEB_PASSWORD.encode()):
        WEB_FAILS["n"] += 1
        if WEB_FAILS["n"] >= 5: WEB_FAILS.update(n=0, until=time.time() + 300)
        return web.Response(status=401)
    WEB_FAILS["n"] = 0; res = web.json_response({})
    res.set_cookie("t", WEB_TOKEN, httponly=True, samesite="Strict", max_age=86400); return res

async def web_state(req):
    if not _web_ok(req): return web.Response(status=401)
    store = CandleStore()
    sym = req.query.get("symbol") if req.query.get("symbol") in SYMBOLS else STATE.selected_symbol
    payout = get_asset_payout(sym) or PAYOUT_PCT; now = time.time()
    if now - STATE._stats_cache["ts"] > STATS_CACHE_TTL:
        STATE._stats_cache.update(data={k: strategy_stats(k) for k in STRATEGIES}, ts=now)
    return web.json_response({
        "connected": STATE.connected, "balance": STATE.account_balance, "demo": bool(STATE.account_is_demo),
        "auto": STATE.auto_trade_enabled, "locked": is_account_locked(), "symbols": SYMBOLS,
        "strategies": [{"key": k, "name": n, "on": STATE.strategy == k, "stats": STATE._stats_cache["data"].get(k, "—")} for k, n in STRATEGIES.items()],
        "pairs": list(STATE.trade_pairs), "stats": store.trade_stats(), "payout": round(payout),
        "breakeven": round(100 / (1 + payout / 100), 1), "trades": [list(x) for x in store.recent_trades(20)],
        "candles": [list(x) for x in (store.load_candles_for_chart(sym, 60, period=CONFIG["timeframe_sec"]) or [])]})

async def web_action(req):
    if not _web_ok(req): return web.Response(status=401)
    try: data = await req.json()
    except Exception: return web.Response(status=400)
    if data.get("toggle") and not is_account_locked(): STATE.auto_trade_enabled = not STATE.auto_trade_enabled
    if data.get("strategy"): toggle_strategy(str(data["strategy"]))
    if (p := data.get("pair")) in SYMBOLS:
        if p in STATE.trade_pairs:
            if len(STATE.trade_pairs) > 1: STATE.trade_pairs.discard(p)
        else: STATE.trade_pairs.add(p)
    if data.get("session"):
        _write_session(str(data["session"])); STATE.consecutive_41 = 0
        if STATE.ws: await STATE.ws.close()
    return web.json_response({})

async def start_web():
    site = web.Application()
    site.add_routes([web.get("/", web_index), web.post("/api/login", web_login), web.get("/api/state", web_state), web.post("/api/action", web_action)])
    runner = web.AppRunner(site, access_log=None); await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", WEB_PORT).start()
    print(f"[WEB] port={WEB_PORT} password={WEB_PASSWORD}")

def build_telegram_app():
    b = Application.builder().token(BOT_TOKEN).connect_timeout(60).read_timeout(60)
    return (b.proxy(PROXY_URL).get_updates_proxy(PROXY_URL) if PROXY_URL else b).build()

async def main():
    app = None
    if BOT_TOKEN:
        app = build_telegram_app()
        app.add_handler(TypeHandler(Update, only_owner), group=-1)
        for cmd, hnd in [("start", cmd_start), ("status", cmd_status), ("stats", cmd_stats), ("backtest", cmd_backtest),
                         ("ablation", cmd_ablation), ("signal", cmd_signal), ("future", cmd_future),
                         ("reset_lock", cmd_reset_lock), ("update_session", cmd_update_session), ("set_timeframe", cmd_set_timeframe)]:
            app.add_handler(CommandHandler(cmd, hnd))
        app.add_handler(CallbackQueryHandler(on_callback))
        if str(CHAT_ID).lstrip("-").isdigit():
            app.add_handler(MessageHandler(filters.Chat(chat_id=int(CHAT_ID)) & (filters.PHOTO | filters.VIDEO | filters.ANIMATION), on_admin_media_message))
        await app.initialize()
        try: await app.bot.delete_webhook(drop_pending_updates=True)
        except Exception: pass
        await app.start(); await app.updater.start_polling(drop_pending_updates=True)
        await send_card(app, CHAT_ID, "welcome", welcome_banner(None), reply_markup=build_main_keyboard())
    await start_web()
    tasks = [
        asyncio.create_task(payout_watcher(app, CHAT_ID)),
        asyncio.create_task(analytics_loop(app, CHAT_ID)),
        asyncio.create_task(connection_monitor(app, CHAT_ID)),
    ]
    try: await run_signal_engine(WS_URL, STATE.selected_symbol, app, CHAT_ID)
    finally:
        for t in tasks: t.cancel()
        await asyncio.gather(*tasks, return_exceptions=True)
        if app: await app.updater.stop(); await app.stop(); await app.shutdown()

if __name__ == "__main__":
    asyncio.run(main())