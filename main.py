import asyncio
import csv
import json
import os
import threading
import time
from datetime import datetime, timezone
import numpy as np
import pandas as pd
import pytz
import requests
import telebot
from telebot import types
from telethon import TelegramClient
import websockets

# ==========================================
# CONFIG (البيانات المثبتة مباشرة)
# ==========================================
TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "9138191298:AAF-qgQQ5gOk_U-Qcnc1_ZbqYiv8wqHE0ro")
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "8456056018")
ADMIN_USER_ID = int(os.getenv("ADMIN_USER_ID", "8456056018"))

API_ID = int(os.getenv("TG_API_ID", "27485469"))
API_HASH = os.getenv("TG_API_HASH", "544459a0701b32741254945b08daebfe")
USERBOT_SESSION = os.getenv("USERBOT_SESSION", "mtf_userbot_session")

BOT_USERNAME = os.getenv("BOT_USERNAME", "YourBotUsername")
SOURCE_CHANNEL = os.getenv("SOURCE_CHANNEL", "@lb2_c")
DEV_HANDLE = os.getenv("DEV_HANDLE", "@Y7Y2Y")

DATA_SOURCE = os.getenv("DATA_SOURCE", "yfinance").lower()
TWELVE_DATA_API_KEY = os.getenv("TWELVE_DATA_API_KEY", "")

WS_BRIDGE_HOST = os.getenv("WS_BRIDGE_HOST", "0.0.0.0")
WS_BRIDGE_PORT = int(os.getenv("WS_BRIDGE_PORT", "8765"))
WS_BRIDGE_TOKEN = os.getenv("WS_BRIDGE_TOKEN", "rw_9K4mP7xL2vQ8nZ3jT6wB5cH1yF0dG8sR")

SYMBOLS = [
    {"display": "XAUUSDm", "label": "الذهب", "yf": "GC=F", "td": "XAU/USD", "pip_size": 0.1},
    {"display": "EURUSDm", "label": "يورو/دولار", "yf": "EURUSD=X", "td": "EUR/USD", "pip_size": 0.0001},
    {"display": "GBPUSDm", "label": "باوند/دولار", "yf": "GBPUSD=X", "td": "GBP/USD", "pip_size": 0.0001},
    {"display": "USDJPYm", "label": "دولار/ين", "yf": "USDJPY=X", "td": "USD/JPY", "pip_size": 0.01},
]

TIMEZONE = pytz.timezone("Asia/Baghdad")
TRADING_START_HOUR = 10   # 10:00 صباحاً بتوقيت بغداد
TRADING_END_HOUR = 21     # 09:00 مساءً بتوقيت بغداد
CHECK_INTERVAL_SEC = 60

RSI_PERIOD = 14
BB_PERIOD = 20
BB_STD = 2.0
EMA_FAST = 50
EMA_SLOW = 200
ATR_PERIOD = 14
ATR_SL_MULT = 1.5
RR_TP1 = 1.5
RR_TP2 = 2.5

STATE_FILE = "last_candles.csv"
SIGNALS_LOG_FILE = "signals_log.csv"
CONSENTS_FILE = "user_consents.json"
LAST_MSG_FILE = "last_bot_messages.json"

bot = telebot.TeleBot(TELEGRAM_BOT_TOKEN, parse_mode="HTML")
state_lock = threading.Lock()
mt5_live_ticks = {}
last_market_snapshot = {
    "updated_at": "لم يتم الفحص بعد",
    "status": "بانتظار الجلسة",
    "prices": {},
}


# ==========================================
# فحص جاهزية Telethon (API_ID / API_HASH)
# ==========================================
def check_telethon_config() -> None:
    async def _probe():
        client = TelegramClient(USERBOT_SESSION, API_ID, API_HASH)
        await client.connect()
        authorized = await client.is_user_authorized()
        print(f"[TELETHON] Connected. API_ID={API_ID} | Authorized={authorized}")
        await client.disconnect()

    try:
        asyncio.run(_probe())
    except Exception as e:
        print(f"[TELETHON] Probe note: {e}")


# ==========================================
# أدوات التخزين والحالة
# ==========================================
def load_json_file(path: str, default: dict) -> dict:
    if not os.path.exists(path):
        return dict(default)
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
            return data if isinstance(data, dict) else dict(default)
    except Exception:
        return dict(default)


def save_json_file(path: str, data: dict) -> None:
    with state_lock:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)


def get_user_consent(user_id: int) -> bool:
    consents = load_json_file(CONSENTS_FILE, {})
    return bool(consents.get(str(user_id), {}).get("accepted", False))


def set_user_consent(user_id: int, accepted: bool) -> None:
    consents = load_json_file(CONSENTS_FILE, {})
    consents[str(user_id)] = {
        "accepted": accepted,
        "updated_at": datetime.now(TIMEZONE).strftime("%Y-%m-%d %H:%M:%S"),
    }
    save_json_file(CONSENTS_FILE, consents)


def get_all_accepted_users() -> list[int]:
    consents = load_json_file(CONSENTS_FILE, {})
    users = []
    for uid_str, info in consents.items():
        if isinstance(info, dict) and info.get("accepted") is True:
            try:
                users.append(int(uid_str))
            except ValueError:
                continue
    return users


def delete_previous_message(chat_id: int) -> None:
    msgs = load_json_file(LAST_MSG_FILE, {})
    prev_msg_id = msgs.get(str(chat_id))
    if prev_msg_id:
        try:
            bot.delete_message(chat_id, int(prev_msg_id))
        except Exception:
            pass


def send_replace_message(chat_id: int, text: str, reply_markup=None) -> None:
    delete_previous_message(chat_id)
    sent = bot.send_message(
        chat_id,
        text,
        reply_markup=reply_markup,
        disable_web_page_preview=True,
    )
    msgs = load_json_file(LAST_MSG_FILE, {})
    msgs[str(chat_id)] = sent.message_id
    save_json_file(LAST_MSG_FILE, msgs)


def build_user_mention(user) -> str:
    full_name = (user.first_name or "") + (f" {user.last_name}" if user.last_name else "")
    full_name = full_name.strip() or "متداول"
    safe_name = full_name.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    return f'<a href="tg://user?id={user.id}">{safe_name}</a>'


# ==========================================
# الكليشات والأزرار (بدون إيموجيات)
# ==========================================
def disclaimer_keyboard() -> types.InlineKeyboardMarkup:
    kb = types.InlineKeyboardMarkup(row_width=1)
    kb.add(types.InlineKeyboardButton("التالي", callback_data="consent_next"))
    return kb


def agreement_keyboard() -> types.InlineKeyboardMarkup:
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.add(
        types.InlineKeyboardButton("أوافق", callback_data="consent_agree"),
        types.InlineKeyboardButton("لا أوافق", callback_data="consent_decline"),
    )
    kb.add(types.InlineKeyboardButton("رجوع لإخلاء المسؤولية", callback_data="consent_disclaimer"))
    return kb


def main_menu_keyboard() -> types.InlineKeyboardMarkup:
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.add(
        types.InlineKeyboardButton("الأزواج المعتمدة", callback_data="info_pairs"),
        types.InlineKeyboardButton("المؤشرات والتحليل", callback_data="info_indicators"),
    )
    kb.add(
        types.InlineKeyboardButton("ساعات التداول", callback_data="info_sessions"),
        types.InlineKeyboardButton("إدارة المخاطر", callback_data="info_risk"),
    )
    kb.add(
        types.InlineKeyboardButton("حالة السوق الآن", callback_data="info_status"),
        types.InlineKeyboardButton("اتفاقية الاستخدام", callback_data="info_terms"),
    )
    kb.add(types.InlineKeyboardButton("فتح البوت", url=f"https://t.me/{BOT_USERNAME.lstrip('@')}"))
    return kb


def back_menu_keyboard() -> types.InlineKeyboardMarkup:
    kb = types.InlineKeyboardMarkup(row_width=1)
    kb.add(types.InlineKeyboardButton("القائمة الرئيسية", callback_data="menu_main"))
    return kb


def signal_keyboard() -> types.InlineKeyboardMarkup:
    kb = types.InlineKeyboardMarkup(row_width=1)
    kb.add(types.InlineKeyboardButton("فتح البوت", url=f"https://t.me/{BOT_USERNAME.lstrip('@')}"))
    return kb


def disclaimer_text() -> str:
    return (
        "<b>إخلاء المسؤولية</b>\n"
        "────────────────────\n"
        "البيانات والإشارات الصادرة عن هذا النظام مخصصة لأغراض التحليل الفني والتعليمي فقط، "
        "ولا تُعد توصية استثمارية ملزمة أو ضماناً لتحقيق أرباح.\n\n"
        "تداول الذهب والعملات والسلع ينطوي على مخاطر مرتفعة قد تؤدي إلى خسارة جزء من رأس المال أو كامله. "
        "المسؤولية الكاملة عن حجم العقد ووقف الخسارة وتنفيذ الأوامر تقع على عاتقك وحدك.\n\n"
        "اضغط على (التالي) لقراءة اتفاقية الاستخدام."
    )


def agreement_text() -> str:
    return (
        "<b>اتفاقية الاستخدام</b>\n"
        "────────────────────\n"
        "باستخدامك لهذه الأداة فإنك تقر بما يلي:\n"
        "1. التحقق من الأسعار والسبريد على حسابك (مثل MT5) قبل فتح أي صفقة.\n"
        "2. عدم الاعتماد الأعمى على الإشارات الآلية وتطبيق إدارة المخاطر في كل عملية.\n"
        "3. الالتزام بقوانين السوق والمنصة التي تتداول عبرها.\n"
        "4. يحق لإدارة النظام إيقاف أو تعديل الفلاتر والمصادر عند الحاجة.\n\n"
        "هل توافق على الشروط أعلاه لتفعيل استقبال الإشارات؟"
    )


def welcome_text(user_mention: str) -> str:
    return (
        f"أهلاً بك {user_mention}\n"
        "────────────────────\n"
        "نظام التحليل الفني متعدد الفريمات (H1 + M15) جاهز لمتابعة الأسواق المعتمدة "
        "وإرسال الإشارات عند إغلاق الشموع وفق فلتر الجلسات.\n\n"
        f"قناة المصدر: {SOURCE_CHANNEL}\n"
        f"المطور: {DEV_HANDLE}\n\n"
        "اختر قسماً من الأزرار أدناه للاطلاع على التفاصيل:"
    )


def format_signal_message(symbol_cfg: dict, sig: dict, now_bg_str: str) -> str:
    side_ar = "شراء (BUY)" if sig["side"] == "BUY" else "بيع (SELL)"
    return (
        "إشارة تداول جديدة\n"
        "────────────────────\n"
        f"الزوج: {symbol_cfg['display']} ({symbol_cfg['label']})\n"
        f"الاتجاه: {side_ar}\n"
        "الفريم: M15 (مفلتر بـ H1)\n"
        f"سعر الدخول: {sig['entry']:.5f}\n"
        f"وقف الخسارة (SL): {sig['sl']:.5f}\n"
        f"الهدف الأول (TP1): {sig['tp1']:.5f}\n"
        f"الهدف الثاني (TP2): {sig['tp2']:.5f}\n"
        f"مؤشر RSI: {sig['rsi']:.1f}\n"
        f"السبب الفني: {sig['reason']}\n"
        f"التوقيت (بغداد): {now_bg_str}\n"
        "────────────────────\n"
        "تنبيه: راجع السبريد والسيولة قبل التنفيذ."
    )


# ==========================================
# معالجات أوامر وأزرار تليجرام
# ==========================================
@bot.message_handler(commands=["start"])
def handle_start(message: types.Message) -> None:
    chat_id = message.chat.id
    user_id = message.from_user.id

    try:
        bot.delete_message(chat_id, message.message_id)
    except Exception:
        pass

    if get_user_consent(user_id):
        mention = build_user_mention(message.from_user)
        send_replace_message(chat_id, welcome_text(mention), reply_markup=main_menu_keyboard())
    else:
        send_replace_message(chat_id, disclaimer_text(), reply_markup=disclaimer_keyboard())


@bot.callback_query_handler(func=lambda call: True)
def handle_callbacks(call: types.CallbackQuery) -> None:
    chat_id = call.message.chat.id
    user_id = call.from_user.id
    data = call.data or ""

    try:
        bot.answer_callback_query(call.id)
    except Exception:
        pass

    if data == "consent_disclaimer":
        send_replace_message(chat_id, disclaimer_text(), reply_markup=disclaimer_keyboard())
        return

    if data == "consent_next":
        send_replace_message(chat_id, agreement_text(), reply_markup=agreement_keyboard())
        return

    if data == "consent_agree":
        set_user_consent(user_id, True)
        mention = build_user_mention(call.from_user)
        send_replace_message(chat_id, welcome_text(mention), reply_markup=main_menu_keyboard())
        return

    if data == "consent_decline":
        set_user_consent(user_id, False)
        text = (
            "تم تسجيل عدم الموافقة\n"
            "────────────────────\n"
            "لن يتم تفعيل استقبال الإشارات التلقائية لهذا الحساب.\n"
            "يمكنك إعادة قراءة الشروط والموافقة في أي وقت عبر زر العودة."
        )
        kb = types.InlineKeyboardMarkup(row_width=1)
        kb.add(types.InlineKeyboardButton("إعادة عرض إخلاء المسؤولية", callback_data="consent_disclaimer"))
        send_replace_message(chat_id, text, reply_markup=kb)
        return

    if not get_user_consent(user_id):
        send_replace_message(chat_id, disclaimer_text(), reply_markup=disclaimer_keyboard())
        return

    if data == "menu_main":
        mention = build_user_mention(call.from_user)
        send_replace_message(chat_id, welcome_text(mention), reply_markup=main_menu_keyboard())
        return

    if data == "info_pairs":
        text = (
            "الأزواج المعتمدة\n"
            "────────────────────\n"
            "1. XAUUSDm (الذهب): السيولة الأعلى والحركة الفنية الأبرز.\n"
            "2. EURUSDm (يورو/دولار): سبريد منخفض واستقرار مناسب للمؤشرات.\n"
            "3. GBPUSDm (باوند/دولار): حركة سريعة تتطلب التزاماً صارماً بـ SL.\n"
            "4. USDJPYm (دولار/ين): اتجاهات واضحة في الجلسات النشطة."
        )
        send_replace_message(chat_id, text, reply_markup=back_menu_keyboard())
        return

    if data == "info_indicators":
        text = (
            "المؤشرات ونظام التحليل\n"
            "────────────────────\n"
            "- فلتر الاتجاه (H1): EMA 50 و EMA 200 لتحديد الصعود أو الهبوط.\n"
            "- الدخول (M15): إغلاق الشمعة بعد ارتداد من حدود Bollinger Bands.\n"
            "- الزخم (M15): RSI لتجنب الدخول في مناطق التشبع المعاكسة.\n"
            "- التقلب (ATR): حساب SL و TP ديناميكياً حسب حركة السوق."
        )
        send_replace_message(chat_id, text, reply_markup=back_menu_keyboard())
        return

    if data == "info_sessions":
        text = (
            "ساعات التداول المعتمدة (بتوقيت بغداد)\n"
            "────────────────────\n"
            f"- نافذة الفحص والإشارات: {TRADING_START_HOUR:02d}:00 إلى {TRADING_END_HOUR:02d}:00.\n"
            "- ذروة السيولة: تداخل جلستي لندن ونيويورك.\n"
            "- الإيقاف التلقائي: عطلة السبت والأحد وفترة الإغلاق اليومي."
        )
        send_replace_message(chat_id, text, reply_markup=back_menu_keyboard())
        return

    if data == "info_risk":
        text = (
            "إدارة المخاطر\n"
            "────────────────────\n"
            "- لا تدخل بحجم لوت يتجاوز قدرة الحساب على تحمّل الانعكاس.\n"
            "- التزم بوقف الخسارة (SL) المرفق مع كل إشارة.\n"
            "- يُنصح بتأمين الصفقة أو جني جزء من الربح عند TP1."
        )
        send_replace_message(chat_id, text, reply_markup=back_menu_keyboard())
        return

    if data == "info_status":
        with state_lock:
            snap = dict(last_market_snapshot)
            prices = dict(snap.get("prices", {}))
            ticks = dict(mt5_live_ticks)

        prices_lines = []
        for k, v in prices.items():
            if k in ticks:
                t = ticks[k]
                prices_lines.append(f"- {k}: {v} (spread: {t['spread']})")
            else:
                prices_lines.append(f"- {k}: {v}")
        prices_block = "\n".join(prices_lines) if prices_lines else "- لا توجد أسعار مسجلة بعد"
        text = (
            "حالة السوق والنظام\n"
            "────────────────────\n"
            f"الحالة: {snap.get('status', 'غير معروف')}\n"
            f"آخر تحديث (بغداد): {snap.get('updated_at', '-')}\n"
            f"{prices_block}"
        )
        send_replace_message(chat_id, text, reply_markup=back_menu_keyboard())
        return

    if data == "info_terms":
        send_replace_message(chat_id, agreement_text(), reply_markup=agreement_keyboard())
        return


# ==========================================
# طبقة WebSocket Bridge (استقبال لقطات MT5)
# ==========================================
async def _ws_handler(websocket):
    try:
        async for raw_msg in websocket:
            payload = json.loads(raw_msg)
            if payload.get("token") != WS_BRIDGE_TOKEN:
                await websocket.send(json.dumps({"ok": False, "error": "unauthorized"}))
                continue

            symbol = str(payload.get("symbol", "")).strip()
            bid = payload.get("bid")
            ask = payload.get("ask")
            if symbol and bid is not None:
                bid_f = float(bid)
                ask_f = float(ask) if ask is not None else bid_f
                with state_lock:
                    mt5_live_ticks[symbol] = {
                        "bid": bid_f,
                        "ask": ask_f,
                        "spread": round(ask_f - bid_f, 5),
                        "updated_at": datetime.now(TIMEZONE).strftime("%Y-%m-%d %H:%M:%S"),
                    }
                    last_market_snapshot["prices"][symbol] = f"{bid_f:.5f}"
                    last_market_snapshot["updated_at"] = datetime.now(TIMEZONE).strftime("%Y-%m-%d %H:%M")
                    last_market_snapshot["status"] = "متصل عبر WebSocket Bridge"

                await websocket.send(json.dumps({"ok": True, "symbol": symbol}))
    except Exception as e:
        print(f"[WS_BRIDGE] error: {e}")


def start_ws_bridge_thread() -> None:
    def _runner():
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)

        async def _serve():
            try:
                async with websockets.serve(_ws_handler, WS_BRIDGE_HOST, WS_BRIDGE_PORT):
                    print(f"[WS_BRIDGE] Listening on ws://{WS_BRIDGE_HOST}:{WS_BRIDGE_PORT}")
                    await asyncio.Future()
            except Exception as e:
                print(f"[WS_BRIDGE] Failed to bind: {e}")

        loop.run_until_complete(_serve())

    t = threading.Thread(target=_runner, daemon=True)
    t.start()


# ==========================================
# أدوات الوقت والفلترة
# ==========================================
def is_trading_allowed_baghdad() -> tuple[bool, str]:
    now_bg = datetime.now(TIMEZONE)
    weekday = now_bg.weekday()
    hour = now_bg.hour

    if weekday in (5, 6):
        return False, "عطلة نهاية الأسبوع (السوق مغلق)"
    if hour == 0 or hour >= 23:
        return False, "فترة إغلاق يومي / سبريد مرتفع"
    if not (TRADING_START_HOUR <= hour < TRADING_END_HOUR):
        return False, f"خارج ساعات التداول ({TRADING_START_HOUR:02d}:00 - {TRADING_END_HOUR:02d}:00 بغداد)"
    return True, "ضمن ساعات التداول"


# ==========================================
# طبقة جلب البيانات (Data Layer)
# ==========================================
def fetch_yfinance_candles(ticker: str, interval: str, range_str: str) -> pd.DataFrame:
    url = f"https://query1.finance.yahoo.com/v8/finance/chart/{ticker}"
    params = {"interval": interval, "range": range_str}
    headers = {"User-Agent": "Mozilla/5.0"}

    for attempt in range(3):
        try:
            resp = requests.get(url, params=params, headers=headers, timeout=15)
            resp.raise_for_status()
            data = resp.json()
            result = data["chart"]["result"][0]
            timestamps = result["timestamp"]
            quote = result["indicators"]["quote"][0]

            df = pd.DataFrame({
                "time": pd.to_datetime(timestamps, unit="s", utc=True),
                "open": quote["open"],
                "high": quote["high"],
                "low": quote["low"],
                "close": quote["close"],
            })
            return df.dropna().reset_index(drop=True)
        except Exception:
            if attempt == 2:
                raise
            time.sleep(2 * (attempt + 1))
    return pd.DataFrame()


def fetch_twelvedata_candles(symbol: str, interval: str, outputsize: int = 260) -> pd.DataFrame:
    url = "https://api.twelvedata.com/time_series"
    params = {
        "symbol": symbol,
        "interval": interval,
        "outputsize": outputsize,
        "apikey": TWELVE_DATA_API_KEY,
    }

    for attempt in range(3):
        try:
            resp = requests.get(url, params=params, timeout=15)
            resp.raise_for_status()
            payload = resp.json()
            if "values" not in payload:
                raise RuntimeError(payload.get("message", "TwelveData error"))

            df = pd.DataFrame(payload["values"])
            df["time"] = pd.to_datetime(df["datetime"], utc=True)
            for col in ("open", "high", "low", "close"):
                df[col] = df[col].astype(float)
            return df[["time", "open", "high", "low", "close"]].sort_values("time").reset_index(drop=True)
        except Exception:
            if attempt == 2:
                raise
            time.sleep(2 * (attempt + 1))
    return pd.DataFrame()


def get_candles(sym_cfg: dict, tf: str) -> pd.DataFrame:
    if DATA_SOURCE == "twelvedata" and TWELVE_DATA_API_KEY:
        interval = "1h" if tf == "H1" else "15min"
        return fetch_twelvedata_candles(sym_cfg["td"], interval=interval, outputsize=260)
    if tf == "H1":
        return fetch_yfinance_candles(sym_cfg["yf"], interval="60m", range_str="30d")
    return fetch_yfinance_candles(sym_cfg["yf"], interval="15m", range_str="10d")


# ==========================================
# طبقة المؤشرات والتحليل (Analysis Engine)
# ==========================================
def compute_indicators(df: pd.DataFrame) -> pd.DataFrame:
    out = df.copy()
    out["ema_fast"] = out["close"].ewm(span=EMA_FAST, adjust=False).mean()
    out["ema_slow"] = out["close"].ewm(span=EMA_SLOW, adjust=False).mean()

    delta = out["close"].diff()
    gain = delta.clip(lower=0).rolling(RSI_PERIOD).mean()
    loss = (-delta.clip(upper=0)).rolling(RSI_PERIOD).mean()
    rs = gain / loss.replace(0, np.nan)
    out["rsi"] = 100 - (100 / (1 + rs))

    mid = out["close"].rolling(BB_PERIOD).mean()
    std = out["close"].rolling(BB_PERIOD).std()
    out["bb_upper"] = mid + BB_STD * std
    out["bb_lower"] = mid - BB_STD * std

    prev_close = out["close"].shift(1)
    tr = pd.concat([
        out["high"] - out["low"],
        (out["high"] - prev_close).abs(),
        (out["low"] - prev_close).abs(),
    ], axis=1).max(axis=1)
    out["atr"] = tr.rolling(ATR_PERIOD).mean()
    return out


def evaluate_signal(h1_df: pd.DataFrame, m15_df: pd.DataFrame) -> dict | None:
    if len(h1_df) < EMA_SLOW + 5 or len(m15_df) < max(EMA_SLOW, BB_PERIOD, ATR_PERIOD) + 5:
        return None

    h1 = compute_indicators(h1_df)
    m15 = compute_indicators(m15_df)

    h1_last = h1.iloc[-2]
    c_prev = m15.iloc[-3]
    c_last = m15.iloc[-2]

    if pd.isna(h1_last["ema_slow"]) or pd.isna(c_last["atr"]) or pd.isna(c_last["rsi"]):
        return None

    h1_trend = "BULLISH" if h1_last["ema_fast"] > h1_last["ema_slow"] else "BEARISH"
    entry = float(c_last["close"])
    atr = float(c_last["atr"])
    sl_dist = atr * ATR_SL_MULT

    if (
        h1_trend == "BULLISH"
        and c_prev["close"] <= c_prev["bb_lower"]
        and c_last["close"] > c_last["bb_lower"]
        and c_last["rsi"] < 45
        and c_last["close"] > c_last["open"]
    ):
        sl = entry - sl_dist
        return {
            "side": "BUY",
            "candle_time": c_last["time"].isoformat(),
            "entry": entry,
            "sl": sl,
            "tp1": entry + sl_dist * RR_TP1,
            "tp2": entry + sl_dist * RR_TP2,
            "rsi": float(c_last["rsi"]),
            "reason": "اتجاه H1 صاعد + ارتداد من الحد السفلي لبولنجر M15 + RSI داعم",
        }

    if (
        h1_trend == "BEARISH"
        and c_prev["close"] >= c_prev["bb_upper"]
        and c_last["close"] < c_last["bb_upper"]
        and c_last["rsi"] > 55
        and c_last["close"] < c_last["open"]
    ):
        sl = entry + sl_dist
        return {
            "side": "SELL",
            "candle_time": c_last["time"].isoformat(),
            "entry": entry,
            "sl": sl,
            "tp1": entry - sl_dist * RR_TP1,
            "tp2": entry - sl_dist * RR_TP2,
            "rsi": float(c_last["rsi"]),
            "reason": "اتجاه H1 هابط + ارتداد من الحد العلوي لبولنجر M15 + RSI داعم",
        }

    return None


# ==========================================
# منع التكرار والتسجيل
# ==========================================
def load_last_candles() -> dict[str, str]:
    state = {}
    if not os.path.exists(STATE_FILE):
        return state
    with open(STATE_FILE, "r", newline="", encoding="utf-8") as f:
        for row in csv.reader(f):
            if len(row) == 2:
                state[row[0]] = row[1]
    return state


def save_last_candles(state: dict[str, str]) -> None:
    with state_lock:
        with open(STATE_FILE, "w", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            for k, v in state.items():
                writer.writerow([k, v])


def log_signal(symbol_display: str, sig: dict) -> None:
    file_exists = os.path.exists(SIGNALS_LOG_FILE)
    with state_lock:
        with open(SIGNALS_LOG_FILE, "a", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            if not file_exists:
                writer.writerow(["timestamp_utc", "symbol", "side", "entry", "sl", "tp1", "tp2", "rsi", "candle_time"])
            writer.writerow([
                datetime.now(timezone.utc).isoformat(),
                symbol_display,
                sig["side"],
                round(sig["entry"], 5),
                round(sig["sl"], 5),
                round(sig["tp1"], 5),
                round(sig["tp2"], 5),
                round(sig["rsi"], 2),
                sig["candle_time"],
            ])


def broadcast_signal(text: str) -> None:
    kb = signal_keyboard()
    recipients = set(get_all_accepted_users())
    if TELEGRAM_CHAT_ID:
        try:
            recipients.add(int(TELEGRAM_CHAT_ID))
        except ValueError:
            recipients.add(TELEGRAM_CHAT_ID)

    for target in recipients:
        try:
            bot.send_message(target, text, reply_markup=kb, disable_web_page_preview=True)
        except Exception as e:
            print(f"[ERROR] Broadcast failed for {target}: {e}")


# ==========================================
# حلقة التحليل الخلفية
# ==========================================
def market_scanner_loop() -> None:
    last_candles = load_last_candles()
    while True:
        now_bg = datetime.now(TIMEZONE)
        allowed, reason = is_trading_allowed_baghdad()
        with state_lock:
            last_market_snapshot["updated_at"] = now_bg.strftime("%Y-%m-%d %H:%M")
            if "WebSocket Bridge" not in last_market_snapshot["status"]:
                last_market_snapshot["status"] = reason

        if not allowed:
            time.sleep(CHECK_INTERVAL_SEC)
            continue

        for sym_cfg in SYMBOLS:
            key = sym_cfg["display"]
            try:
                h1_df = get_candles(sym_cfg, "H1")
                m15_df = get_candles(sym_cfg, "M15")
                if m15_df.empty or len(m15_df) < 3:
                    continue

                with state_lock:
                    if key not in mt5_live_ticks:
                        last_market_snapshot["prices"][key] = f"{float(m15_df.iloc[-1]['close']):.5f}"
                closed_candle_time = m15_df.iloc[-2]["time"].isoformat()
                if last_candles.get(key) == closed_candle_time:
                    continue

                sig = evaluate_signal(h1_df, m15_df)
                last_candles[key] = closed_candle_time
                save_last_candles(last_candles)

                if sig:
                    log_signal(key, sig)
                    msg = format_signal_message(sym_cfg, sig, now_bg.strftime("%Y-%m-%d %H:%M"))
                    broadcast_signal(msg)
                    print(f"[SIGNAL] {key} -> {sig['side']} @ {sig['entry']:.5f}")
            except Exception as e:
                print(f"[ERROR] {key}: {e}")

        time.sleep(CHECK_INTERVAL_SEC)


def main() -> None:
    check_telethon_config()
    start_ws_bridge_thread()
    scanner = threading.Thread(target=market_scanner_loop, daemon=True)
    scanner.start()
    print("Bot, WebSocket bridge, and MTF scanner running...")
    bot.infinity_polling(skip_pending=True, timeout=30, long_polling_timeout=30)


if __name__ == "__main__":
    main()
