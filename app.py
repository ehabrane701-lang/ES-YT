from __future__ import annotations

import asyncio
import base64
import copy
import datetime
from dataclasses import dataclass, field
from datetime import datetime as dt_datetime, timedelta, timezone
from enum import Enum
from functools import cmp_to_key, wraps
import hashlib
import hmac
import io
import json
import os
import re
import secrets
import shutil
import signal
import socket
import struct
import subprocess
import sys
import threading
import time
import unittest
import urllib.error
import urllib.parse
import urllib.request
from urllib.parse import unquote, urlparse
import zipfile
import zlib
from pathlib import Path
from typing import Any, Awaitable, Callable, Dict, List, Optional, Tuple, Union

from fastapi import FastAPI, Header, HTTPException, Request, Response
from fastapi.responses import FileResponse, HTMLResponse, JSONResponse, StreamingResponse
from pydantic import BaseModel

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
INDEX_HTML_PATH = os.path.join(BASE_DIR, "index.html")

# ==============================================================================
# 0. إعدادات الموقع المركزية والثوابت (config)
# ==============================================================================

BRAND_FIRST: str = "NEXUS"
BRAND_SECOND: str = "VPS"
BRAND_NAME: str = f"{BRAND_FIRST} {BRAND_SECOND}"

SUPPORT_TELEGRAM_URL: str = "https://t.me/Y_20_20"
SUPPORT_EMAIL: str = ""

AUTH_EMAIL_DOMAIN: str = "nexus.internal"
USERNAME_REGEX = re.compile(r"^[a-z0-9._-]{3,20}$")

CONSOLE_BG_KEY: str = "far3on_console_bg"
DEFAULT_CONSOLE_BG: str = "/console-bg.svg"


def username_to_email(input_value: str) -> str:
    v = input_value.strip().lower()
    return v if "@" in v else f"{v}@{AUTH_EMAIL_DOMAIN}"


def email_to_username(email: Optional[str]) -> str:
    return (email or "").replace(f"@{AUTH_EMAIL_DOMAIN}", "")


# ==============================================================================
# 1. المخزن الدائم والإغلاق الآمن (store)
# ==============================================================================

Doc = Dict[str, Any]


class AuthRecord:
    def __init__(
        self,
        uid: str,
        email: str,
        displayName: str,
        photoURL: str,
        salt: str,
        hash: str,
        createdAt: int,
    ):
        self.uid = uid
        self.email = email
        self.displayName = displayName
        self.photoURL = photoURL
        self.salt = salt
        self.hash = hash
        self.createdAt = createdAt

    def to_dict(self) -> Dict[str, Any]:
        return {
            "uid": self.uid,
            "email": self.email,
            "displayName": self.displayName,
            "photoURL": self.photoURL,
            "salt": self.salt,
            "hash": self.hash,
            "createdAt": self.createdAt,
        }

    @classmethod
    def from_dict(cls, d: Dict[str, Any]) -> "AuthRecord":
        return cls(
            uid=str(d.get("uid", "")),
            email=str(d.get("email", "")),
            displayName=str(d.get("displayName", "")),
            photoURL=str(d.get("photoURL", "")),
            salt=str(d.get("salt", "")),
            hash=str(d.get("hash", "")),
            createdAt=int(d.get("createdAt", 0)),
        )


DATA_DIR: str = os.environ.get("DATA_DIR") or str(Path(BASE_DIR) / "data")
DB_FILE: str = str(Path(DATA_DIR) / "db.json")

collections: Dict[str, Dict[str, Doc]] = {}
authByEmail: Dict[str, AuthRecord] = {}
authByUid: Dict[str, AuthRecord] = {}

_store_lock = threading.RLock()
_flush_timer: Optional[threading.Timer] = None
_store_dirty = False
_shutdown_hooks: List[Callable[[], Any]] = []
_shutting_down = False


def genId() -> str:
    return base64.urlsafe_b64encode(secrets.token_bytes(10)).decode("ascii").rstrip("=")


def _snapshot() -> str:
    with _store_lock:
        cols: Dict[str, Dict[str, Doc]] = {}
        for cp, docs in collections.items():
            if len(docs) > 0:
                cols[cp] = copy.deepcopy(docs)
        auth: Dict[str, Dict[str, Any]] = {}
        for uid, rec in authByUid.items():
            auth[uid] = rec.to_dict()
        return json.dumps({"collections": cols, "auth": auth}, ensure_ascii=False, indent=2)


def flushSync() -> None:
    with _store_lock:
        Path(DATA_DIR).mkdir(parents=True, exist_ok=True)
        tmp = DB_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(_snapshot())
            f.flush()
            os.fsync(f.fileno())
        try:
            os.chmod(tmp, 0o600)
        except OSError:
            pass
        os.replace(tmp, DB_FILE)


def _flush_worker() -> None:
    global _flush_timer, _store_dirty
    with _store_lock:
        _flush_timer = None
        if not _store_dirty:
            return
        _store_dirty = False
        try:
            flushSync()
        except Exception as e:
            print(f"[store] فشل حفظ البيانات: {e}", file=sys.stderr)


def markDirty() -> None:
    global _flush_timer, _store_dirty
    with _store_lock:
        _store_dirty = True
        if _flush_timer is not None:
            return
        t = threading.Timer(0.3, _flush_worker)
        t.daemon = True
        _flush_timer = t
        t.start()


def flushNow() -> None:
    global _flush_timer, _store_dirty
    with _store_lock:
        if _flush_timer is not None:
            _flush_timer.cancel()
            _flush_timer = None
        if _store_dirty:
            _store_dirty = False
            try:
                flushSync()
            except Exception as e:
                print(f"[store] فشل حفظ البيانات: {e}", file=sys.stderr)


def loadStore() -> None:
    with _store_lock:
        Path(DATA_DIR).mkdir(parents=True, exist_ok=True)
        collections.clear()
        authByEmail.clear()
        authByUid.clear()
        if not os.path.exists(DB_FILE):
            return
        try:
            with open(DB_FILE, "r", encoding="utf-8") as f:
                raw = json.load(f)
            if not isinstance(raw, dict):
                raise ValueError("Invalid DB root")
            for cp, docs in (raw.get("collections") or {}).items():
                if isinstance(docs, dict):
                    collections[str(cp)] = {
                        str(k): dict(v) for k, v in docs.items() if isinstance(v, dict)
                    }
            for rec_data in (raw.get("auth") or {}).values():
                if isinstance(rec_data, dict) and rec_data.get("uid") and rec_data.get("email"):
                    rec = AuthRecord.from_dict(rec_data)
                    authByEmail[rec.email] = rec
                    authByUid[rec.uid] = rec
        except Exception:
            backup = str(Path(DATA_DIR) / f"db.corrupt-{int(time.time() * 1000)}.json")
            try:
                os.replace(DB_FILE, backup)
            except OSError:
                pass
            print(f"[store] ملف البيانات تالف، تم نقله إلى {backup} والبدء من جديد.", file=sys.stderr)


def onShutdown(fn: Callable[[], Any]) -> None:
    with _store_lock:
        _shutdown_hooks.append(fn)


def isShuttingDown() -> bool:
    return _shutting_down


def runShutdownHooks() -> None:
    global _shutting_down
    with _store_lock:
        if _shutting_down:
            return
        _shutting_down = True
        hooks = list(_shutdown_hooks)
    for fn in hooks:
        try:
            res = fn()
            if hasattr(res, "__await__"):
                try:
                    loop = asyncio.get_running_loop()
                    loop.create_task(res)
                except RuntimeError:
                    asyncio.run(res)
        except Exception as e:
            print(f"[shutdown] {e}", file=sys.stderr)
    flushNow()


def _signal_handler(_signum: int, _frame: Any) -> None:
    runShutdownHooks()
    sys.exit(0)


for _sig in (signal.SIGINT, signal.SIGTERM):
    try:
        signal.signal(_sig, _signal_handler)
    except Exception:
        pass

for _extra_sig_name in ("SIGHUP", "SIGBREAK"):
    _s = getattr(signal, _extra_sig_name, None)
    if _s is not None:
        try:
            signal.signal(_s, _signal_handler)
        except Exception:
            pass

loadStore()


def getDoc(cp: str, doc_id: str) -> Optional[Doc]:
    with _store_lock:
        col = collections.get(cp)
        if not col:
            return None
        d = col.get(doc_id)
        return copy.deepcopy(d) if d is not None else None


def putDoc(cp: str, doc_id: str, data: Doc) -> None:
    with _store_lock:
        col = collections.get(cp)
        if col is None:
            col = {}
            collections[cp] = col
        col[doc_id] = copy.deepcopy(data)
        markDirty()


def removeDoc(cp: str, doc_id: str) -> None:
    with _store_lock:
        col = collections.get(cp)
        if col is not None:
            col.pop(doc_id, None)
            if not col:
                collections.pop(cp, None)
        prefix = f"{cp}/{doc_id}/"
        for key in [k for k in collections.keys() if k.startswith(prefix)]:
            collections.pop(key, None)
        markDirty()


def listDocs(cp: str) -> List[Tuple[str, Doc]]:
    with _store_lock:
        col = collections.get(cp)
        if not col:
            return []
        return [(k, copy.deepcopy(v)) for k, v in col.items()]


def saveAuth(rec: AuthRecord) -> None:
    with _store_lock:
        authByEmail[rec.email] = rec
        authByUid[rec.uid] = rec
        markDirty()


# ==============================================================================
# 2. النماذج والأنواع والخطط (types)
# ==============================================================================

class Plan(str, Enum):
    FREE = "free"
    PREMIUM = "premium"
    UNLIMITED = "unlimited"


class ServerStatus(str, Enum):
    RUNNING = "running"
    STOPPED = "stopped"
    STARTING = "starting"
    ERROR = "error"
    SUSPENDED = "suspended"


class ServerLanguage(str, Enum):
    PYTHON = "python"
    JAVASCRIPT = "javascript"
    PHP = "php"


@dataclass
class SubscriptionInfo:
    plan_id: str
    plan_name: str
    status: str  # "active" | "expired" | "cancelled"
    starts_at: Any
    expires_at: Any
    server_limit: int
    ram_mb: int
    cpu_cores: float
    storage_gb: int
    project_limit: int
    assigned_by: Optional[str] = None
    assigned_at: Any = None
    approved_at: Any = None


@dataclass
class UserProfile:
    uid: str
    email: str
    display_name: Optional[str]
    photo_url: Optional[str]
    plan: Plan
    server_count: int
    balance: float
    created_at: Any
    telegram: Optional[str] = None
    is_banned: bool = False
    role: str = "user"  # "admin" | "user"
    subscription: Optional[SubscriptionInfo] = None
    console_bg: Optional[str] = None


@dataclass
class ServerInstance:
    id: str
    owner_id: str
    name: str
    language: ServerLanguage
    status: ServerStatus
    plan: Plan
    ip: str
    cpu: float
    ram: float
    created_at: Any
    version: Optional[str] = None
    main_file: Optional[str] = None
    expires_at: Any = None
    last_renewed_at: Any = None
    is_suspended: bool = False
    ram_limit_mb: Optional[int] = None
    cpu_limit_cores: Optional[float] = None
    storage_limit_gb: Optional[int] = None
    project_limit: Optional[int] = None
    auto_renew: bool = False


@dataclass
class Activity:
    id: str
    uid: str
    type: str
    description: str
    created_at: Any
    server_id: Optional[str] = None
    server_name: Optional[str] = None


@dataclass
class ServerFile:
    id: str
    server_id: str
    name: str
    content: str
    path: str
    type: str  # "file" | "folder"
    updated_at: Any


@dataclass
class DatabaseInstance:
    id: str
    server_id: str
    name: str
    type: str  # "mysql" | "postgresql" | "mongodb"
    user: str
    host: str
    port: int
    created_at: Any


@dataclass
class BackupInstance:
    id: str
    server_id: str
    name: str
    size: int
    status: str  # "completed" | "pending" | "failed"
    created_at: Any


@dataclass
class CustomPlan:
    id: str
    name: str
    price: float
    currency: str
    duration_days: int
    server_limit: int
    ram_mb: int
    cpu_cores: float
    storage_gb: int
    project_limit: int
    enabled: bool = True
    description: Optional[str] = None


@dataclass
class PaymentMethod:
    id: str
    name: str
    type: str  # "usdt" | "vodafone" | "manual"
    account: str
    network: Optional[str] = None
    instructions: Optional[str] = None
    enabled: bool = True


@dataclass
class RechargeRequest:
    id: str
    uid: str
    email: str
    telegram: str
    amount: float
    status: str  # "pending" | "approved" | "rejected"
    created_at: Any
    screenshot_url: Optional[str] = None
    screenshot_data_url: Optional[str] = None
    screenshot_name: Optional[str] = None
    method_id: Optional[str] = None
    method_name: Optional[str] = None
    method_account: Optional[str] = None
    method_network: Optional[str] = None
    plan_id: Optional[str] = None
    plan_snapshot: Optional[CustomPlan] = None
    currency: Optional[str] = None
    plan_name: Optional[str] = None
    reference: Optional[str] = None
    reviewed_at: Any = None
    review_note: Optional[str] = None


@dataclass
class GlobalSettings:
    is_site_closed: bool = False
    premium_plan_price: float = 300
    allow_free_plans: bool = True
    allow_premium_plans: bool = True
    exempted_emails: List[str] = field(default_factory=list)
    site_name: Optional[str] = None
    maintenance_message: Optional[str] = None
    announcement: Optional[str] = None
    default_balance: float = 0
    max_free_servers: int = 1
    plans: List[CustomPlan] = field(default_factory=list)
    payment_methods: List[PaymentMethod] = field(default_factory=list)


@dataclass
class PlanDetails:
    id: Plan
    name: str
    price: float
    features: List[str]
    server_limit: int


PLAN_DETAILS_MAP: Dict[Plan, PlanDetails] = {
    Plan.FREE: PlanDetails(
        id=Plan.FREE,
        name="الخطة المجانية",
        price=0,
        features=["خادم واحد فقط", "معالج مشترك", "512MB رام", "دعم مجتمعي"],
        server_limit=1,
    ),
    Plan.PREMIUM: PlanDetails(
        id=Plan.PREMIUM,
        name="الخطة المميزة",
        price=300,
        features=["خوادم غير محدودة", "معالج مخصص", "4GB رام", "دعم بأولوية"],
        server_limit=100,
    ),
    Plan.UNLIMITED: PlanDetails(
        id=Plan.UNLIMITED,
        name="خطة المشرف (غير محدودة)",
        price=0,
        features=["خوادم غير محدودة", "موارد غير محدودة", "دعم فوري", "صلاحيات كاملة"],
        server_limit=9999,
    ),
}


# ==============================================================================
# 3. إشعارات تيليجرام وإرسال الملفات للشات (notifications)
# ==============================================================================

tg_token: str = os.environ.get("TELEGRAM_BOT_TOKEN") or "8058542693:AAFVDuPpoEMzqPZnYbY6Trnw-CxGs_YwTGY"
tg_owner_chat_id: str = os.environ.get("TELEGRAM_OWNER_CHAT_ID") or "1002670694"
tg_owner_username: str = (
    (os.environ.get("TELEGRAM_OWNER_USERNAME") or "Y_20_20")
    .lstrip("@")
    .strip()
    .lower()
)


def _tg_send_sync(chat_id: Union[str, int], message: str) -> None:
    if not tg_token:
        return
    url = f"https://api.telegram.org/bot{tg_token}/sendMessage"
    payload = json.dumps(
        {
            "chat_id": chat_id,
            "text": message[:3900],
            "disable_web_page_preview": True,
        }
    ).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=5.0) as resp:
            if resp.status < 200 or resp.status >= 300:
                print(f"[telegram] sendMessage failed: {resp.status}", file=sys.stderr)
    except urllib.error.HTTPError as e:
        print(f"[telegram] sendMessage failed: {e.code}", file=sys.stderr)
    except Exception as error:
        print(f"[telegram] notification error: {error}", file=sys.stderr)


def _tg_send_document_sync(chat_id: Union[str, int], filename: str, file_bytes: bytes, caption: str = "") -> Tuple[bool, str]:
    if not tg_token:
        return False, "لم يتم ضبط TELEGRAM_BOT_TOKEN في الخادم"
    boundary = "----NexusBoundary" + secrets.token_hex(8)
    parts: List[bytes] = []

    def add_field(name: str, val: str) -> None:
        parts.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n{val}\r\n".encode("utf-8"))

    add_field("chat_id", str(chat_id))
    if caption:
        add_field("caption", caption[:1000])

    parts.append(
        f"--{boundary}\r\nContent-Disposition: form-data; name=\"document\"; filename=\"{filename}\"\r\n"
        f"Content-Type: application/octet-stream\r\n\r\n".encode("utf-8")
    )
    parts.append(file_bytes)
    parts.append(f"\r\n--{boundary}--\r\n".encode("utf-8"))

    body = b"".join(parts)
    url = f"https://api.telegram.org/bot{tg_token}/sendDocument"
    req = urllib.request.Request(
        url,
        data=body,
        headers={"Content-Type": f"multipart/form-data; boundary={boundary}"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=15.0) as resp:
            if 200 <= resp.status < 300:
                return True, ""
            return False, f"خطأ تيليجرام: {resp.status}"
    except Exception as e:
        return False, str(e)


async def sendTelegram(chatId: Union[str, int], message: str) -> None:
    await asyncio.to_thread(_tg_send_sync, chatId, message)


async def sendTelegramDocument(chatId: Union[str, int], filename: str, file_bytes: bytes, caption: str = "") -> Tuple[bool, str]:
    return await asyncio.to_thread(_tg_send_document_sync, chatId, filename, file_bytes, caption)


async def notifyOwner(message: str) -> None:
    linked_doc = getDoc("telegramLinks", tg_owner_username) if tg_owner_username else None
    linked = linked_doc.get("chatId") if linked_doc else None
    destination = tg_owner_chat_id or (str(linked) if linked is not None else "")
    if not destination:
        return
    await sendTelegram(destination, message)


async def notifyTelegramUser(username: Optional[str], message: str) -> None:
    key = str(username or "").lstrip("@").strip().lower()
    if not key:
        return
    link = getDoc("telegramLinks", key)
    if link and link.get("chatId") is not None:
        await sendTelegram(str(link["chatId"]), message)


# ==============================================================================
# 4. الأمان وتحديد المعدل وسجل الأحداث (security)
# ==============================================================================

WINDOW_MS = 5 * 60_000
API_LIMIT = 300
AUTH_WINDOW_MS = 15 * 60_000
AUTH_LIMIT = 15
MAX_BUCKETS = 20_000

_buckets: Dict[str, Dict[str, Any]] = {}
_alertCooldown: Dict[str, float] = {}
_eventCooldown: Dict[str, float] = {}
_sec_lock = threading.RLock()


def _now_ms() -> float:
    return time.time() * 1000.0


def maskIp(ip: str) -> str:
    value = str(ip or "unknown")
    if value.lower().startswith("::ffff:"):
        value = value[7:]
    if "." in value:
        parts = value.split(".")
        if len(parts) == 4:
            return ".".join([parts[0], parts[1], parts[2], "0"])
    if ":" in value:
        parts = value.split(":")
        return ":".join(parts[:4]) + "::"
    return "unknown"


def sameOrigin(origin: str, host: str, configuredOrigin: str = "") -> bool:
    try:
        parsed = urllib.parse.urlparse(origin)
        if not parsed.scheme or not parsed.netloc:
            return False
        parsed_origin = f"{parsed.scheme.lower()}://{parsed.netloc.lower()}"
        if configuredOrigin:
            cfg = urllib.parse.urlparse(configuredOrigin)
            if not cfg.scheme or not cfg.netloc:
                return False
            cfg_origin = f"{cfg.scheme.lower()}://{cfg.netloc.lower()}"
            return parsed_origin == cfg_origin
        return parsed.netloc.lower() == str(host).lower() and parsed.scheme.lower() in ("http", "https")
    except Exception:
        return False


_SUSPICIOUS_RE = re.compile(
    r"(?:\.\./|\.\.\\|%2e%2e|\x00|\.(?:env|git)(?:/|$)|/\.git(?:/|$)|/wp-admin(?:/|$)|phpmyadmin)",
    re.IGNORECASE,
)


def isSuspiciousPath(url: str) -> bool:
    try:
        decoded = urllib.parse.unquote(url)
    except Exception:
        return True
    return bool(_SUSPICIOUS_RE.search(decoded))


def _client_ip(request: Request) -> str:
    if request.client and request.client.host:
        return request.client.host
    return "unknown"


@dataclass
class SecurityEvent:
    event: str
    method: str
    path: str
    ip: str
    detail: str
    at: float


class SecurityCenter:
    def __init__(self, max_events: int = 500) -> None:
        self._lock = threading.Lock()
        self._max_events = max_events
        self._events: List[SecurityEvent] = []

    def report(
        self,
        event: str,
        method: str,
        path: str,
        raw_ip: Optional[str],
        detail: str,
    ) -> SecurityEvent:
        item = SecurityEvent(
            event=event,
            method=method.upper(),
            path=path,
            ip=maskIp(raw_ip or "unknown"),
            detail=detail,
            at=time.time(),
        )
        with self._lock:
            self._events.insert(0, item)
            if len(self._events) > self._max_events:
                self._events = self._events[: self._max_events]
        return item

    def list_events(self, limit_count: int = 150) -> List[Dict[str, Any]]:
        with self._lock:
            sliced = self._events[: max(0, limit_count)]
        return [
            {
                "event": e.event,
                "method": e.method,
                "path": e.path,
                "ip": e.ip,
                "detail": e.detail,
                "at": e.at,
            }
            for e in sliced
        ]


security_center = SecurityCenter()


def writeSecurityEvent(event: str, req: Request, detail: str = "") -> None:
    raw_ip = _client_ip(req)
    security_center.report(event, req.method, str(req.url.path or ""), raw_ip, detail)
    event_key = f"{event}:{maskIp(raw_ip)}"
    now_val = _now_ms()
    with _sec_lock:
        if _eventCooldown.get(event_key, 0.0) > now_val:
            return
        _eventCooldown[event_key] = now_val + 60_000
        try:
            Path(DATA_DIR).mkdir(parents=True, exist_ok=True, mode=0o700)
            record = (
                json.dumps(
                    {
                        "at": time.strftime("%Y-%m-%dT%H:%M:%S.000Z", time.gmtime()),
                        "event": event,
                        "ip": maskIp(raw_ip),
                        "method": req.method,
                        "path": str(req.url.path or "")[:180],
                        "detail": detail[:240],
                    },
                    ensure_ascii=False,
                )
                + "\n"
            )
            file_path = Path(DATA_DIR) / "security-events.jsonl"
            try:
                if file_path.exists() and file_path.stat().st_size > 2 * 1024 * 1024:
                    os.replace(str(file_path), f"{file_path}.{int(now_val)}.old")
            except OSError:
                pass
            with open(file_path, "a", encoding="utf-8") as f:
                f.write(record)
            try:
                os.chmod(file_path, 0o600)
            except OSError:
                pass
        except Exception as error:
            print(f"[security-audit] write failed: {error}", file=sys.stderr)


def limited(key: str, max_req: int, windowMs: int) -> Tuple[bool, int]:
    now_val = _now_ms()
    with _sec_lock:
        bucket = _buckets.get(key)
        if not bucket or bucket["resetAt"] <= now_val:
            bucket = {"count": 0, "resetAt": now_val + windowMs, "blockedUntil": None}
            _buckets[key] = bucket
        if bucket.get("blockedUntil") and bucket["blockedUntil"] > now_val:
            return False, max(1, int((bucket["blockedUntil"] - now_val + 999) // 1000))
        bucket["count"] += 1
        if bucket["count"] > max_req:
            bucket["blockedUntil"] = now_val + min(windowMs, 15 * 60_000)
            return False, max(1, int((bucket["blockedUntil"] - now_val + 999) // 1000))
        if len(_buckets) > MAX_BUCKETS:
            for k in [
                k
                for k, v in _buckets.items()
                if (v.get("blockedUntil") or v["resetAt"]) <= now_val
            ]:
                _buckets.pop(k, None)
            while len(_buckets) > MAX_BUCKETS:
                first_key = next(iter(_buckets), None)
                if first_key is None:
                    break
                _buckets.pop(first_key, None)
        return True, 0


def setHeaders(response: Response, production: bool) -> None:
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["X-Frame-Options"] = "SAMEORIGIN"
    response.headers["Referrer-Policy"] = "strict-origin-when-cross-origin"
    response.headers["Permissions-Policy"] = "camera=(), microphone=(), geolocation=(), payment=()"
    response.headers["Cross-Origin-Opener-Policy"] = "same-origin-allow-popups"
    response.headers["X-Permitted-Cross-Domain-Policies"] = "none"
    response.headers["Content-Security-Policy"] = "; ".join(
        [
            "default-src 'self' https:",
            "base-uri 'self'",
            "object-src 'none'",
            "frame-ancestors 'self' https://web.telegram.org https://*.telegram.org",
            "form-action 'self'",
            "img-src 'self' data: blob: https:",
            "font-src 'self' data: https://fonts.gstatic.com",
            "style-src 'self' 'unsafe-inline' https://fonts.googleapis.com https://cdnjs.cloudflare.com",
            "script-src 'self' 'unsafe-inline' 'unsafe-eval' blob: https://telegram.org https://cdnjs.cloudflare.com",
            "worker-src 'self' blob: https://cdnjs.cloudflare.com",
            "connect-src 'self' https: ws: wss: blob:",
        ]
    )
    if production:
        response.headers["Strict-Transport-Security"] = "max-age=31536000; includeSubDomains"


def reportSecurityIncident(kind: str, req: Request, detail: str = "", alert: bool = False) -> None:
    writeSecurityEvent(kind, req, detail)
    if not alert:
        return
    raw_ip = _client_ip(req)
    key = f"{kind}:{maskIp(raw_ip)}"
    now_val = _now_ms()
    with _sec_lock:
        if _alertCooldown.get(key, 0.0) > now_val:
            return
        _alertCooldown[key] = now_val + 10 * 60_000
    msg = (
        f"NEXUS VPS | تنبيه أمني\n"
        f"الحدث: {kind}\n"
        f"IP: {maskIp(raw_ip)}\n"
        f"المسار: {str(req.url.path)[:120]}\n"
        f"التفاصيل: {detail[:180]}"
    )
    try:
        loop = asyncio.get_running_loop()
        loop.create_task(notifyOwner(msg))
    except RuntimeError:
        pass


def _sec_cleanup_loop() -> None:
    while True:
        time.sleep(60.0)
        now_val = _now_ms()
        with _sec_lock:
            for k in [
                k
                for k, v in _buckets.items()
                if v["resetAt"] <= now_val and (not v.get("blockedUntil") or v["blockedUntil"] <= now_val)
            ]:
                _buckets.pop(k, None)
            for k in [k for k, u in _alertCooldown.items() if u <= now_val]:
                _alertCooldown.pop(k, None)
            for k in [k for k, u in _eventCooldown.items() if u <= now_val]:
                _eventCooldown.pop(k, None)


threading.Thread(target=_sec_cleanup_loop, daemon=True).start()


def installSecurity(app: FastAPI, production: bool) -> None:
    @app.middleware("http")
    async def security_middleware(request: Request, call_next):
        req_path = request.url.path
        method = request.method.upper()

        if method in ("POST", "PUT", "PATCH", "DELETE"):
            origin = request.headers.get("origin")
            if origin and not sameOrigin(
                origin,
                request.headers.get("host") or "",
                os.environ.get("PUBLIC_ORIGIN") or "",
            ):
                writeSecurityEvent("origin_rejected", request, "Cross-origin state-changing request")
                resp = JSONResponse(
                    status_code=403,
                    content={"error": {"code": "ORIGIN_REJECTED", "message": "مصدر الطلب غير مسموح"}},
                )
                setHeaders(resp, production)
                if req_path.startswith("/api"):
                    resp.headers["Cache-Control"] = "no-store"
                return resp

        if req_path.startswith("/api") and isSuspiciousPath(str(request.url)):
            reportSecurityIncident("suspicious_path", request, "Rejected suspicious API path", True)
            resp = JSONResponse(status_code=404, content={"message": "Not found"})
            setHeaders(resp, production)
            resp.headers["Cache-Control"] = "no-store"
            return resp

        if req_path.startswith("/api"):
            raw_ip = _client_ip(request)
            ip_hash = hashlib.sha256(raw_ip.encode("utf-8")).hexdigest()[:24]
            auth_route = req_path.startswith("/api/auth")
            allowed, retry = limited(
                f"{'auth' if auth_route else 'api'}:{ip_hash}",
                AUTH_LIMIT if auth_route else API_LIMIT,
                AUTH_WINDOW_MS if auth_route else WINDOW_MS,
            )
            if not allowed:
                if auth_route:
                    reportSecurityIncident(
                        "authentication_rate_limited", request, "Authentication rate limit exceeded", True
                    )
                else:
                    writeSecurityEvent("rate_limited", request, "API route")
                resp = JSONResponse(
                    status_code=429,
                    content={"error": {"code": "RATE_LIMITED", "message": "طلبات كثيرة. حاول مرة أخرى بعد قليل."}},
                )
                resp.headers["Retry-After"] = str(retry)
                setHeaders(resp, production)
                resp.headers["Cache-Control"] = "no-store"
                return resp

        response = await call_next(request)
        setHeaders(response, production)
        if req_path.startswith("/api"):
            response.headers["Cache-Control"] = "no-store"
        return response


# ==============================================================================
# 5. قراءة وكتابة وبث ملفات ZIP (zip_engine)
# ==============================================================================


class ZipError(Exception):
    pass


def _build_crc_table() -> List[int]:
    table: List[int] = []
    for n in range(256):
        c = n
        for _ in range(8):
            if c & 1:
                c = 0xEDB88320 ^ (c >> 1)
            else:
                c = c >> 1
        table.append(c & 0xFFFFFFFF)
    return table


CRC_TABLE = _build_crc_table()


def crc32(buf: Union[bytes, bytearray, memoryview]) -> int:
    c = 0xFFFFFFFF
    for b in buf:
        c = CRC_TABLE[(c ^ b) & 0xFF] ^ (c >> 8)
    return (c ^ 0xFFFFFFFF) & 0xFFFFFFFF


class ZipEntry:
    def __init__(
        self,
        name: str,
        isDir: bool,
        isSymlink: bool,
        method: int,
        flags: int,
        crc: int,
        compSize: int,
        size: int,
        offset: int,
    ):
        self.name = name
        self.isDir = isDir
        self.isSymlink = isSymlink
        self.method = method
        self.flags = flags
        self.crc = crc
        self.compSize = compSize
        self.size = size
        self.offset = offset


def readZipEntries(buf: Union[bytes, bytearray], maxEntries: int = 20000) -> List[ZipEntry]:
    data = bytes(buf)
    if len(data) < 22:
        raise ZipError("This is not a valid ZIP file")
    eocd = -1
    lowest = max(0, len(data) - 22 - 65535)
    for i in range(len(data) - 22, lowest - 1, -1):
        if struct.unpack_from("<I", data, i)[0] == 0x06054B50:
            eocd = i
            break
    if eocd < 0:
        raise ZipError("This is not a valid ZIP file")

    total, cdSize, cdOffset = struct.unpack_from("<HII", data, eocd + 10)
    if total == 0xFFFF or cdSize == 0xFFFFFFFF or cdOffset == 0xFFFFFFFF:
        raise ZipError("ZIP64 archives are not supported")
    if total > maxEntries:
        raise ZipError(f"The archive has too many files (limit {maxEntries})")
    if cdOffset + cdSize > len(data):
        raise ZipError("The ZIP file is corrupted")

    entries: List[ZipEntry] = []
    p = cdOffset
    for _ in range(total):
        if p + 46 > len(data) or struct.unpack_from("<I", data, p)[0] != 0x02014B50:
            raise ZipError("The ZIP file is corrupted")
        madeBy = struct.unpack_from("<H", data, p + 4)[0]
        flags = struct.unpack_from("<H", data, p + 8)[0]
        method = struct.unpack_from("<H", data, p + 10)[0]
        crc, compSize, size = struct.unpack_from("<III", data, p + 16)
        nameLen, extraLen, commentLen = struct.unpack_from("<HHH", data, p + 28)
        extAttr, offset = struct.unpack_from("<II", data, p + 38)
        name_bytes = data[p + 46 : p + 46 + nameLen]
        name = name_bytes.decode("utf-8", errors="replace")
        unix_mode = (extAttr >> 16) if (madeBy >> 8) == 3 else 0
        entries.append(
            ZipEntry(
                name=name,
                isDir=name.endswith("/") or name.endswith("\\"),
                isSymlink=(unix_mode & 0o170000) == 0o120000,
                method=method,
                flags=flags,
                crc=crc,
                compSize=compSize,
                size=size,
                offset=offset,
            )
        )
        p += 46 + nameLen + extraLen + commentLen
    return entries


def readEntryData(buf: Union[bytes, bytearray], e: ZipEntry) -> bytes:
    data = bytes(buf)
    if e.flags & 1:
        raise ZipError(f'"{e.name}" is password protected')
    o = e.offset
    if o + 30 > len(data) or struct.unpack_from("<I", data, o)[0] != 0x04034B50:
        raise ZipError("The ZIP file is corrupted")
    fname_len, extra_len = struct.unpack_from("<HH", data, o + 26)
    start = o + 30 + fname_len + extra_len
    raw = data[start : start + e.compSize]
    if len(raw) != e.compSize:
        raise ZipError("The ZIP file is corrupted")

    if e.method == 0:
        out = raw
    elif e.method == 8:
        try:
            decomp = zlib.decompressobj(-zlib.MAX_WBITS)
            out = decomp.decompress(raw, max(1, e.size) + 1) + decomp.flush()
            if len(out) > max(1, e.size):
                raise ZipError(f'Could not decompress "{e.name}"')
        except ZipError:
            raise
        except Exception:
            raise ZipError(f'Could not decompress "{e.name}"')
    else:
        raise ZipError(f'"{e.name}" uses an unsupported compression method')

    if len(out) != e.size or crc32(out) != e.crc:
        raise ZipError(f'"{e.name}" is corrupted')
    return out


def _dos_date_time(d: datetime.datetime) -> Tuple[int, int]:
    year = max(1980, d.year)
    dos_time = ((d.hour & 0x1F) << 11) | ((d.minute & 0x3F) << 5) | ((d.second // 2) & 0x1F)
    dos_date = (((year - 1980) & 0x7F) << 9) | ((d.month & 0x0F) << 5) | (d.day & 0x1F)
    return dos_time, dos_date


class ZipWriter:
    def __init__(self, write_fn: Callable[[bytes], Union[None, Awaitable[None]]]):
        self._write = write_fn
        self._offset = 0
        self._count = 0
        self._central: List[bytes] = []

    async def _emit(self, b: bytes) -> None:
        res = self._write(b)
        if hasattr(res, "__await__"):
            await res
        self._offset += len(b)

    async def _add(self, name: str, data: bytes, mtime: datetime.datetime, is_dir: bool) -> None:
        name_buf = name.encode("utf-8")
        dos_time, dos_date = _dos_date_time(mtime)
        crc = 0 if is_dir else crc32(data)
        method = 0
        body = b"" if is_dir else data
        if not is_dir and len(data) > 64:
            comp = zlib.compressobj(level=6, method=zlib.DEFLATED, wbits=-zlib.MAX_WBITS)
            deflated = comp.compress(data) + comp.flush()
            if len(deflated) < len(data):
                method = 8
                body = deflated
        flags = 0x0800

        local_offset = self._offset
        if self._offset + 30 + len(name_buf) + len(body) > 0xFFFFFFF0:
            raise ZipError("The backup is too large for the ZIP format")

        local = struct.pack(
            "<IHHHHHIIIHH",
            0x04034B50,
            20,
            flags,
            method,
            dos_time,
            dos_date,
            crc,
            len(body),
            len(data),
            len(name_buf),
            0,
        )

        unix_perm = ((0o040755 if is_dir else 0o100644) << 16) | (0x10 if is_dir else 0)
        rec = struct.pack(
            "<IHHHHHHIIIHHHHHII",
            0x02014B50,
            0x0314,
            20,
            flags,
            method,
            dos_time,
            dos_date,
            crc,
            len(body),
            len(data),
            len(name_buf),
            0,
            0,
            0,
            0,
            unix_perm & 0xFFFFFFFF,
            local_offset,
        )
        self._central.append(rec + name_buf)

        await self._emit(local)
        await self._emit(name_buf)
        if body:
            await self._emit(body)
        self._count += 1

    async def addFile(self, name: str, data: bytes, mtime: datetime.datetime) -> None:
        await self._add(name, data, mtime, False)

    async def addDir(self, name: str, mtime: datetime.datetime) -> None:
        clean_name = name if name.endswith("/") else name + "/"
        await self._add(clean_name, b"", mtime, True)

    async def finish(self) -> None:
        if self._count > 0xFFFE:
            raise ZipError("Too many files for a single ZIP backup")
        cd_start = self._offset
        for c in self._central:
            await self._emit(c)
        cd_size = self._offset - cd_start
        end = struct.pack(
            "<IHHHHIIH",
            0x06054B50,
            0,
            0,
            self._count,
            self._count,
            cd_size,
            cd_start,
            0,
        )
        await self._emit(end)


def createZipWriter(write: Callable[[bytes], Union[None, Awaitable[None]]]) -> ZipWriter:
    return ZipWriter(write)


# ==============================================================================
# 6. مساحة عمل المستخدم والملفات وسلة المحذوفات (workspace)
# ==============================================================================


class WsError(Exception):
    def __init__(self, status: int, message: str):
        super().__init__(message)
        self.status = status
        self.message = message


MB = 1024 * 1024
ws_limits: Dict[str, int] = {
    "quota": (int(float(os.environ.get("USER_QUOTA_MB") or "500"))) * MB,
    "maxUpload": (int(float(os.environ.get("MAX_UPLOAD_MB") or "100"))) * MB,
    "maxEdit": 2 * MB,
    "maxPreview": 1 * MB,
    "trashDays": int(float(os.environ.get("TRASH_DAYS") or "30")),
}

INTERNAL = ".far3on"
USERS_ROOT = str(Path(DATA_DIR) / "users_data")


def userDir(uid: str) -> str:
    digest = hashlib.sha256(uid.encode("utf-8")).hexdigest()[:24]
    return str(Path(USERS_ROOT) / digest)


def internalDir(uid: str, *parts: str) -> str:
    return str(Path(userDir(uid), INTERNAL, *parts))


RESERVED_RE = re.compile(r"^(con|prn|aux|nul|com[1-9]|lpt[1-9])(\..*)?$", re.IGNORECASE)
INVALID_CHARS_RE = re.compile(r'[\\/:*?"<>|\x00-\x1f]')


def checkName(name: str) -> None:
    if not name or len(name) > 150:
        raise WsError(400, "Invalid name")
    if INVALID_CHARS_RE.search(name):
        raise WsError(400, "The name contains characters that are not allowed")
    if name in (".", ".."):
        raise WsError(400, "Invalid name")
    if name.endswith(".") or name.endswith(" "):
        raise WsError(400, "The name cannot end with a dot or a space")
    if RESERVED_RE.match(name):
        raise WsError(400, "This name is reserved by the system")
    if name.lower().startswith(INTERNAL):
        raise WsError(403, "This name is reserved")


def segments(p: Any) -> List[str]:
    if p is None or p == "":
        return []
    if not isinstance(p, str) or len(p) > 1000 or "\x00" in p:
        raise WsError(400, "Invalid path")
    segs = [s for s in p.split("/") if s != ""]
    if len(segs) > 30:
        raise WsError(400, "The path is too deep")
    for s in segs:
        checkName(s)
    return segs


def joinRel(segs: List[str]) -> str:
    return "/".join(segs)


async def ensureRoot(uid: str) -> str:
    root = userDir(uid)
    await asyncio.to_thread(os.makedirs, root, exist_ok=True)
    return root


async def resolve(uid: str, segs: List[str]) -> str:
    root = await ensureRoot(uid)
    root_abs = os.path.abspath(root)
    cur = Path(root)
    checking = True
    for s in segs:
        cur = cur / s
        if not checking:
            continue
        try:
            st = await asyncio.to_thread(os.lstat, str(cur))
            if os.path.islink(str(cur)) or (st.st_mode & 0o170000) == 0o120000:
                raise WsError(403, "Symbolic links are not allowed")
        except WsError:
            raise
        except FileNotFoundError:
            checking = False
        except OSError:
            raise
    cur_abs = os.path.abspath(str(cur))
    if cur_abs != root_abs and not cur_abs.startswith(root_abs + os.sep):
        raise WsError(400, "Invalid path")
    return str(cur)


async def statOrNull(full: str) -> Optional[os.stat_result]:
    try:
        return await asyncio.to_thread(os.lstat, full)
    except FileNotFoundError:
        return None


TEXT_EXT = {
    "py", "pyw", "js", "mjs", "cjs", "ts", "tsx", "jsx", "json", "txt", "md", "html", "htm",
    "css", "php", "sh", "bat", "cmd", "yml", "yaml", "toml", "ini", "cfg", "conf", "env",
    "log", "csv", "tsv", "sql", "xml", "c", "h", "cpp", "hpp", "java", "go", "rs", "rb",
    "lua", "pl", "r", "kt", "swift", "gitignore", "dockerfile", "lock",
}

IMAGE_MIME: Dict[str, str] = {
    "png": "image/png",
    "jpg": "image/jpeg",
    "jpeg": "image/jpeg",
    "gif": "image/gif",
    "webp": "image/webp",
    "bmp": "image/bmp",
    "ico": "image/x-icon",
    "svg": "image/svg+xml",
}

RUNNABLE: Dict[str, str] = {
    "py": "python",
    "pyw": "python",
    "js": "node",
    "mjs": "node",
    "php": "php",
}


def extOf(name: str) -> str:
    i = name.rfind(".")
    if i > 0:
        return name[i + 1 :].lower()
    if name.startswith("."):
        return name[1:].lower()
    return ""


def imageMime(name: str) -> Optional[str]:
    return IMAGE_MIME.get(extOf(name))


def looksBinary(buf: bytes) -> bool:
    return b"\x00" in buf[:8000]


_usageCache: Dict[str, Tuple[float, int]] = {}


def invalidateUsage(uid: str) -> None:
    _usageCache.pop(uid, None)


def _atomic_write_sync(uid: str, full: str, data: Union[bytes, str]) -> None:
    raw = data.encode("utf-8") if isinstance(data, str) else bytes(data)
    tmp_dir = internalDir(uid, "tmp")
    os.makedirs(tmp_dir, exist_ok=True)
    tmp = str(Path(tmp_dir) / f"{int(time.time() * 1000)}-{secrets.token_hex(4)}")
    with open(tmp, "wb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    try:
        os.replace(tmp, full)
    except OSError as e:
        if e.errno in (18, 1, 16, 13):
            with open(full, "wb") as f:
                f.write(raw)
                f.flush()
                os.fsync(f.fileno())
            try:
                os.remove(tmp)
            except OSError:
                pass
        else:
            try:
                os.remove(tmp)
            except OSError:
                pass
            raise


async def atomicWrite(uid: str, full: str, data: Union[bytes, str]) -> None:
    await asyncio.to_thread(_atomic_write_sync, uid, full, data)
    invalidateUsage(uid)


def _dir_size_sync(dir_path: str) -> int:
    total = 0
    stack = [dir_path]
    while stack:
        d = stack.pop()
        try:
            with os.scandir(d) as it:
                for entry in it:
                    full = entry.path
                    try:
                        st = os.lstat(full)
                        if (st.st_mode & 0o170000) == 0o120000:
                            continue
                        if (st.st_mode & 0o170000) == 0o040000:
                            stack.append(full)
                        elif (st.st_mode & 0o170000) == 0o100000:
                            total += st.st_size
                    except OSError:
                        continue
        except OSError:
            continue
    return total


async def usage(uid: str) -> int:
    c = _usageCache.get(uid)
    now_val = time.time() * 1000.0
    if c and (now_val - c[0]) < 20000:
        return c[1]
    bytes_used = await asyncio.to_thread(_dir_size_sync, userDir(uid))
    _usageCache[uid] = (now_val, bytes_used)
    return bytes_used


def quotaFor(uid: str) -> int:
    u = getDoc("users", uid)
    return 0 if (u and u.get("role") == "admin") else ws_limits["quota"]


async def ensureQuota(uid: str, extra: int) -> None:
    q = quotaFor(uid)
    if q > 0 and (await usage(uid)) + extra > q:
        raise WsError(413, f"Not enough storage space (limit {round(q / MB)} MB). Delete some files or empty the trash.")


async def ws_list_entries(uid: str, p: Any) -> List[Dict[str, Any]]:
    segs = segments(p)
    full = await resolve(uid, segs)
    st = await statOrNull(full)
    if not st:
        if not segs:
            return []
        raise WsError(404, "Folder not found")
    if not ((st.st_mode & 0o170000) == 0o040000):
        raise WsError(400, "This is not a folder")

    def _read_entries() -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        with os.scandir(full) as it:
            for e in it:
                if not segs and e.name.lower().startswith(INTERNAL):
                    continue
                try:
                    s = os.lstat(e.path)
                    if (s.st_mode & 0o170000) == 0o120000:
                        continue
                    is_dir = (s.st_mode & 0o170000) == 0o040000
                    out.append(
                        {
                            "name": e.name,
                            "type": "dir" if is_dir else "file",
                            "size": 0 if is_dir else s.st_size,
                            "mtime": int(s.st_mtime * 1000),
                        }
                    )
                except OSError:
                    continue
        out.sort(
            key=lambda a: (
                0 if a["type"] == "dir" else 1,
                a["name"].lower(),
                a["name"],
            )
        )
        return out

    return await asyncio.to_thread(_read_entries)


async def ws_read_file(uid: str, p: Any) -> Dict[str, Any]:
    segs = segments(p)
    if not segs:
        raise WsError(400, "Invalid path")
    full = await resolve(uid, segs)
    st = await statOrNull(full)
    if not st:
        raise WsError(404, "File not found")
    if not ((st.st_mode & 0o170000) == 0o100000):
        raise WsError(400, "This is not a file")
    name = segs[-1]
    ext = extOf(name)
    info: Dict[str, Any] = {
        "name": name,
        "path": joinRel(segs),
        "size": st.st_size,
        "mtime": int(st.st_mtime * 1000),
        "ext": ext,
        "kind": "binary",
        "runnable": ext in RUNNABLE,
        "language": RUNNABLE.get(ext),
        "isZip": ext == "zip",
    }
    if imageMime(name):
        info["kind"] = "image"
        return info
    if st.st_size > ws_limits["maxPreview"]:
        info["kind"] = "large" if ext in TEXT_EXT else "binary"
        return info

    def _read_buf() -> bytes:
        with open(full, "rb") as f:
            return f.read()

    buf = await asyncio.to_thread(_read_buf)
    if looksBinary(buf):
        return info
    info["kind"] = "text"
    info["content"] = buf.decode("utf-8", errors="replace")
    return info


async def ws_raw_file(uid: str, p: Any) -> Dict[str, Any]:
    segs = segments(p)
    if not segs:
        raise WsError(400, "Invalid path")
    full = await resolve(uid, segs)
    st = await statOrNull(full)
    if not st or not ((st.st_mode & 0o170000) == 0o100000):
        raise WsError(404, "File not found")
    return {"full": full, "size": st.st_size, "name": segs[-1]}


async def parentMustBeDir(uid: str, segs: List[str]) -> None:
    parent = await resolve(uid, segs[:-1])
    st = await statOrNull(parent)
    if not st and len(segs) > 1:
        raise WsError(404, "The parent folder does not exist")
    if st and not ((st.st_mode & 0o170000) == 0o040000):
        raise WsError(400, "The parent is not a folder")
    await asyncio.to_thread(os.makedirs, parent, exist_ok=True)


async def ws_write_text(uid: str, p: Any, content: Any) -> None:
    if not isinstance(content, str):
        raise WsError(400, "Invalid content")
    segs = segments(p)
    if not segs:
        raise WsError(400, "Invalid path")
    raw_bytes = content.encode("utf-8")
    byte_len = len(raw_bytes)
    if byte_len > ws_limits["maxEdit"]:
        raise WsError(413, f"The file is too large to save from the editor (limit {ws_limits['maxEdit'] // MB} MB)")
    full = await resolve(uid, segs)
    st = await statOrNull(full)
    if not st:
        raise WsError(404, "File not found")
    if not ((st.st_mode & 0o170000) == 0o100000):
        raise WsError(400, "This is not a file")
    await ensureQuota(uid, max(0, byte_len - st.st_size))
    await atomicWrite(uid, full, raw_bytes)


async def ws_create_file(uid: str, p: Any, content: str = "") -> None:
    segs = segments(p)
    if not segs:
        raise WsError(400, "Invalid path")
    full = await resolve(uid, segs)
    if await statOrNull(full):
        raise WsError(409, "A file or folder with this name already exists")
    await parentMustBeDir(uid, segs)
    raw = content.encode("utf-8") if isinstance(content, str) else b""
    await ensureQuota(uid, len(raw))
    await atomicWrite(uid, full, raw)


async def ws_make_dir(uid: str, p: Any) -> None:
    segs = segments(p)
    if not segs:
        raise WsError(400, "Invalid path")
    full = await resolve(uid, segs)
    if await statOrNull(full):
        raise WsError(409, "A file or folder with this name already exists")
    await parentMustBeDir(uid, segs)
    await asyncio.to_thread(os.makedirs, full, exist_ok=False)


async def ws_rename(uid: str, from_path: Any, to_path: Any) -> None:
    a = segments(from_path)
    b = segments(to_path)
    if not a or not b:
        raise WsError(400, "Invalid path")
    if joinRel(b).startswith(joinRel(a) + "/"):
        raise WsError(400, "You cannot move a folder into itself")
    fa = await resolve(uid, a)
    fb = await resolve(uid, b)
    if not (await statOrNull(fa)):
        raise WsError(404, "Not found")
    if await statOrNull(fb):
        raise WsError(409, "A file or folder with this name already exists")
    await parentMustBeDir(uid, b)
    await asyncio.to_thread(os.replace, fa, fb)
    invalidateUsage(uid)


TRASH_ID_RE = re.compile(r"^\d{10,}-[a-f0-9]{6}$")


def _move_path_sync(from_p: str, to_p: str) -> None:
    try:
        os.replace(from_p, to_p)
    except OSError as e:
        if e.errno != 18:
            raise
        if os.path.isdir(from_p) and not os.path.islink(from_p):
            shutil.copytree(from_p, to_p, symlinks=True)
            shutil.rmtree(from_p, ignore_errors=True)
        else:
            shutil.copy2(from_p, to_p)
            os.remove(from_p)


async def moveToTrash(uid: str, segs: List[str]) -> None:
    if not segs:
        raise WsError(400, "Invalid path")
    full = await resolve(uid, segs)
    st = await statOrNull(full)
    if not st:
        raise WsError(404, "Not found")
    trash_id = f"{int(time.time() * 1000)}-{secrets.token_hex(3)}"
    trash_dir = internalDir(uid, "trash", trash_id)
    is_dir = (st.st_mode & 0o170000) == 0o040000
    size = await asyncio.to_thread(_dir_size_sync, full) if is_dir else st.st_size

    def _do_trash() -> None:
        os.makedirs(trash_dir, exist_ok=True)
        _move_path_sync(full, str(Path(trash_dir) / "item"))
        meta = {
            "id": trash_id,
            "name": segs[-1],
            "originalPath": joinRel(segs),
            "deletedAt": int(time.time() * 1000),
            "isDir": is_dir,
            "size": size,
        }
        with open(str(Path(trash_dir) / "meta.json"), "w", encoding="utf-8") as f:
            json.dump(meta, f, ensure_ascii=False)

    await asyncio.to_thread(_do_trash)
    invalidateUsage(uid)


async def listTrash(uid: str) -> List[Dict[str, Any]]:
    base = internalDir(uid, "trash")
    if not os.path.exists(base):
        return []

    def _read_trash() -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        try:
            ids = os.listdir(base)
        except OSError:
            return []
        for tid in ids:
            if not TRASH_ID_RE.match(tid):
                continue
            meta_file = Path(base) / tid / "meta.json"
            try:
                with open(meta_file, "r", encoding="utf-8") as f:
                    out.append(json.load(f))
            except Exception:
                continue
        out.sort(key=lambda x: x.get("deletedAt", 0), reverse=True)
        return out

    return await asyncio.to_thread(_read_trash)


async def restoreTrash(uid: str, item_id: Any) -> str:
    if not isinstance(item_id, str) or not TRASH_ID_RE.match(item_id):
        raise WsError(400, "Invalid item")
    trash_dir = internalDir(uid, "trash", item_id)
    meta_file = Path(trash_dir) / "meta.json"
    if not meta_file.exists():
        raise WsError(404, "Item not found")
    try:
        with open(meta_file, "r", encoding="utf-8") as f:
            meta = json.load(f)
    except Exception:
        raise WsError(404, "Item not found")

    segs = segments(meta.get("originalPath", ""))
    if not segs:
        raise WsError(400, "Invalid path")
    full = await resolve(uid, segs)
    if await statOrNull(full):
        last = segs[-1]
        dot = last.rfind(".")
        restored = f"{last[:dot]} (restored){last[dot:]}" if dot > 0 else f"{last} (restored)"
        segs = [*segs[:-1], restored]
        full = await resolve(uid, segs)

    def _do_restore() -> None:
        os.makedirs(str(Path(full).parent), exist_ok=True)
        _move_path_sync(str(Path(trash_dir) / "item"), full)
        shutil.rmtree(trash_dir, ignore_errors=True)

    await asyncio.to_thread(_do_restore)
    invalidateUsage(uid)
    return joinRel(segs)


async def purgeTrash(uid: str, item_id: Any = None) -> None:
    base = internalDir(uid, "trash")
    if item_id is None:
        await asyncio.to_thread(shutil.rmtree, base, True)
    else:
        if not isinstance(item_id, str) or not TRASH_ID_RE.match(item_id):
            raise WsError(400, "Invalid item")
        target = str(Path(base) / item_id)
        await asyncio.to_thread(shutil.rmtree, target, True)
    invalidateUsage(uid)


async def purgeOldTrash() -> None:
    cutoff = int(time.time() * 1000) - ws_limits["trashDays"] * 24 * 3600 * 1000
    for uid in list(authByUid.keys()):
        try:
            for item in await listTrash(uid):
                if int(item.get("deletedAt", 0)) < cutoff:
                    await purgeTrash(uid, item.get("id"))
        except Exception:
            pass


async def ws_upload(uid: str, dir_path: Any, name: Any, data: bytes, overwrite: bool) -> Dict[str, Any]:
    if not isinstance(name, str):
        raise WsError(400, "Invalid name")
    checkName(name)
    if len(data) > ws_limits["maxUpload"]:
        raise WsError(413, f"The file is larger than the upload limit ({ws_limits['maxUpload'] // MB} MB)")
    segs = [*segments(dir_path), name]
    full = await resolve(uid, segs)
    st = await statOrNull(full)
    if st and not ((st.st_mode & 0o170000) == 0o100000):
        raise WsError(409, "A folder with this name already exists")
    if st and not overwrite:
        raise WsError(409, "exists")
    await parentMustBeDir(uid, segs)
    await ensureQuota(uid, len(data) - (st.st_size if st else 0))
    if st:
        await moveToTrash(uid, segs)
    await atomicWrite(uid, full, data)
    return {"path": joinRel(segs), "size": len(data)}


async def extractZip(uid: str, destDir: Any, zip_buf: bytes, overwrite: bool) -> Dict[str, Any]:
    dest_segs = segments(destDir)
    dest = await resolve(uid, dest_segs)
    await asyncio.to_thread(os.makedirs, dest, exist_ok=True)

    try:
        entries = readZipEntries(zip_buf)
    except ZipError as e:
        raise WsError(400, str(e))

    total = sum(e.size for e in entries if not e.isDir)
    if total > max(ws_limits["maxUpload"] * 4, 400 * MB):
        raise WsError(413, "The extracted size is too large")
    await ensureQuota(uid, total)

    res: Dict[str, Any] = {"files": 0, "dirs": 0, "skipped": []}

    def skip(name: str, reason: str) -> None:
        if len(res["skipped"]) < 50:
            res["skipped"].append({"name": name, "reason": reason})

    dest_abs = os.path.abspath(dest)

    for e in entries:
        clean = [
            s
            for s in e.name.replace("\\", "/").lstrip("/").split("/")
            if s != "" and s != "."
        ]
        if not clean:
            continue
        if clean[0] == "__MACOSX" or clean[-1] == ".DS_Store":
            continue
        if ".." in clean:
            skip(e.name, "unsafe path")
            continue
        if e.isSymlink:
            skip(e.name, "symbolic link")
            continue
        try:
            for part in clean:
                checkName(part)
        except WsError as err:
            skip(e.name, err.message)
            continue

        target = os.path.abspath(os.path.join(dest, *clean))
        if not target.startswith(dest_abs + os.sep):
            skip(e.name, "unsafe path")
            continue

        try:
            await resolve(uid, [*dest_segs, *clean])
            if e.isDir:
                await asyncio.to_thread(os.makedirs, target, exist_ok=True)
                res["dirs"] += 1
                continue
            existing = await statOrNull(target)
            if existing and not ((existing.st_mode & 0o170000) == 0o100000):
                skip(e.name, "a folder with this name exists")
                continue
            if existing and not overwrite:
                skip(e.name, "already exists")
                continue
            entry_data = readEntryData(zip_buf, e)
            await asyncio.to_thread(os.makedirs, os.path.dirname(target), exist_ok=True)
            if existing:
                await moveToTrash(uid, [*dest_segs, *clean])
            await atomicWrite(uid, target, entry_data)
            res["files"] += 1
        except WsError as err:
            if err.status >= 500:
                raise
            skip(e.name, err.message)
        except ZipError as err:
            skip(e.name, str(err))
        except Exception:
            skip(e.name, "could not be written")

    invalidateUsage(uid)
    return res


async def writeBackup(uid: str, write: Callable[[bytes], Union[None, Awaitable[None]]]) -> None:
    root = await ensureRoot(uid)
    zw = createZipWriter(write)
    stack: List[Tuple[str, str]] = [(root, "")]
    while stack:
        cur_dir, rel = stack.pop()
        try:
            entries = await asyncio.to_thread(lambda d=cur_dir: list(os.scandir(d)))
        except OSError:
            continue
        if not entries and rel:
            await zw.addDir(rel, datetime.datetime.now())
        for e in entries:
            if not rel and e.name.lower().startswith(INTERNAL):
                continue
            full = e.path
            r = f"{rel}/{e.name}" if rel else e.name
            try:
                st = await asyncio.to_thread(os.lstat, full)
                if (st.st_mode & 0o170000) == 0o120000:
                    continue
                if (st.st_mode & 0o170000) == 0o040000:
                    stack.append((full, r))
                elif (st.st_mode & 0o170000) == 0o100000:
                    raw = await asyncio.to_thread(lambda p=full: open(p, "rb").read())
                    mtime = datetime.datetime.fromtimestamp(st.st_mtime)
                    await zw.addFile(r, raw, mtime)
            except OSError:
                continue
    await zw.finish()


# ==============================================================================
# 7. تحليل بنية المشروع واكتشاف ملفات التشغيل (project_analyzer)
# ==============================================================================

MAX_FILES = 2500
MAX_DEPTH = 12
IGNORE_DIRS = {
    "node_modules",
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".next",
    "dist",
    "build",
    ".far3on",
}
PRIORITY_FILES: Dict[str, int] = {
    "main.py": 100,
    "app.py": 96,
    "bot.py": 94,
    "run.py": 88,
    "index.py": 82,
    "server.js": 100,
    "index.js": 96,
    "app.js": 94,
    "main.js": 92,
    "bot.js": 88,
    "index.php": 100,
    "app.php": 90,
    "main.php": 88,
    "index.html": 100,
    "home.html": 80,
}
ANALYZER_LANG: Dict[str, str] = {
    "py": "python",
    "pyw": "python",
    "js": "node",
    "mjs": "node",
    "cjs": "node",
    "php": "php",
    "html": "html",
    "htm": "html",
}


def _analyze_sync(uid: str, requestedPath: Any = "") -> Dict[str, Any]:
    root_path = Path(userDir(uid), *segments(requestedPath))
    root_str = str(root_path)
    try:
        st = os.lstat(root_str)
    except OSError:
        raise WsError(404, "Project folder not found")

    is_symlink = (st.st_mode & 0o170000) == 0o120000
    is_dir = (st.st_mode & 0o170000) == 0o040000
    if not is_dir or is_symlink:
        raise WsError(400, "Choose a project folder")

    result: Dict[str, Any] = {
        "filesScanned": 0,
        "directoriesScanned": 0,
        "totalBytes": 0,
        "languages": {},
        "candidates": [],
        "manifests": [],
        "warnings": [],
        "recommendations": [],
    }

    stack: List[Dict[str, Any]] = [{"dir": root_str, "rel": "", "depth": 0}]
    while stack and result["filesScanned"] < MAX_FILES:
        cur = stack.pop()
        try:
            entries = list(os.scandir(cur["dir"]))
        except OSError:
            continue
        result["directoriesScanned"] += 1

        for ent in entries:
            name = ent.name
            if name.startswith(".") and name != ".env.example":
                continue
            if name in IGNORE_DIRS:
                continue
            full = ent.path
            rel = f"{cur['rel']}/{name}" if cur["rel"] else name
            try:
                info = os.lstat(full)
            except OSError:
                continue
            if (info.st_mode & 0o170000) == 0o120000:
                result["warnings"].append(f"تم تجاهل رابط رمزي: {rel}")
                continue
            if (info.st_mode & 0o170000) == 0o040000:
                if cur["depth"] < MAX_DEPTH:
                    stack.append({"dir": full, "rel": rel, "depth": cur["depth"] + 1})
                continue
            if not ((info.st_mode & 0o170000) == 0o100000):
                continue

            result["filesScanned"] += 1
            result["totalBytes"] += info.st_size
            ext = extOf(name)
            language: Optional[str] = ANALYZER_LANG.get(ext)
            if language:
                result["languages"][language] = result["languages"].get(language, 0) + 1

            base = name.lower()
            if base == "package.json":
                try:
                    with open(full, "r", encoding="utf-8") as f:
                        p = json.load(f)
                    scripts = p.get("scripts") if isinstance(p.get("scripts"), dict) else {}
                    deps = p.get("dependencies") if isinstance(p.get("dependencies"), dict) else {}
                    result["manifests"].append(
                        {
                            "path": rel,
                            "type": "Node.js",
                            "details": [
                                f"name: {str(p.get('name') or 'unnamed')}",
                                f"start: {str(scripts.get('start') or 'غير محدد')}",
                                f"dependencies: {len(deps)}",
                            ],
                        }
                    )
                    if isinstance(p.get("main"), str) and p["main"].strip():
                        parent_rel = rel.rsplit("/", 1)[0] if "/" in rel else ""
                        clean_main = p["main"].lstrip("./")
                        cand_path = f"{parent_rel}/{clean_main}" if parent_rel else clean_main
                        result["candidates"].append(
                            {
                                "path": cand_path,
                                "language": "node",
                                "score": 110,
                                "reasons": ["محدد في package.json كملف main"],
                            }
                        )
                except Exception:
                    result["warnings"].append(f"package.json غير صالح: {rel}")

            if base == "requirements.txt":
                try:
                    with open(full, "r", encoding="utf-8", errors="replace") as f:
                        lines = f.read().splitlines()
                    pkg_count = min(
                        500,
                        len([x for x in lines if x.strip() and not x.strip().startswith("#")]),
                    )
                except OSError:
                    pkg_count = 0
                result["manifests"].append(
                    {
                        "path": rel,
                        "type": "Python requirements",
                        "details": [f"حزم معلنة: {pkg_count}"],
                    }
                )

            if base == "pyproject.toml":
                result["manifests"].append(
                    {
                        "path": rel,
                        "type": "Python project",
                        "details": ["تم العثور على إعدادات المشروع"],
                    }
                )

            if base == "composer.json":
                result["manifests"].append(
                    {
                        "path": rel,
                        "type": "PHP Composer",
                        "details": ["تم العثور على تعريف اعتماديات PHP"],
                    }
                )

            if language and base in PRIORITY_FILES:
                result["candidates"].append(
                    {
                        "path": rel,
                        "language": language,
                        "score": PRIORITY_FILES[base] - cur["depth"] * 3,
                        "reasons": [f"اسم شائع لملف التشغيل: {name}"],
                    }
                )

            if base == "index.html" and not any(x["path"] == rel for x in result["candidates"]):
                result["candidates"].append(
                    {
                        "path": rel,
                        "language": "html",
                        "score": 100 - cur["depth"] * 3,
                        "reasons": ["نقطة دخول موقع ثابت"],
                    }
                )

    if result["filesScanned"] >= MAX_FILES:
        result["warnings"].append(f"توقف الفحص عند الحد الآمن {MAX_FILES} ملف")

    root_abs = os.path.abspath(root_str)
    valid_cands: List[Dict[str, Any]] = []
    for c in result["candidates"]:
        cand_abs = os.path.abspath(os.path.join(root_str, *c["path"].split("/")))
        if cand_abs.startswith(root_abs + os.sep):
            valid_cands.append(c)

    valid_cands.sort(key=lambda b: b["score"], reverse=True)
    result["candidates"] = valid_cands[:30]

    if not result["candidates"]:
        result["recommendations"].append(
            "لم يتم العثور على ملف تشغيل واضح. أضف main.py أو bot.py أو app.py أو server.js أو index.js أو index.php أو index.html."
        )
    if len(result["candidates"]) > 1 and (result["candidates"][0]["score"] - result["candidates"][1]["score"]) < 12:
        result["recommendations"].append(
            "تم العثور على أكثر من ملف محتمل؛ اختر ملف التشغيل بنفسك قبل النشر."
        )
    if any(m["type"] == "Node.js" for m in result["manifests"]) and not any(
        c["language"] == "node" for c in result["candidates"]
    ):
        result["recommendations"].append(
            "يوجد package.json لكن لم يتم تحديد ملف تشغيل JavaScript واضح."
        )
    if any(m["type"] == "Python requirements" for m in result["manifests"]):
        result["recommendations"].append(
            "راجع requirements.txt قبل تثبيت الحزم، وثبّت الاعتماديات في بيئة معزولة."
        )
    result["recommendations"].append(
        "الفحص ثابت للملفات والبيانات الوصفية فقط؛ لا يشغّل المشروع ولا يضمن اكتشاف كل الملفات الضارة."
    )
    return result


async def analyzeProject(uid: str, requestedPath: Any = "") -> Dict[str, Any]:
    return await asyncio.to_thread(_analyze_sync, uid, requestedPath)


# ==============================================================================
# 8. مشغّل العمليات والمفسّرات والسجلات (runner)
# ==============================================================================

IS_WIN = sys.platform.startswith("win")
LOG_MAX = 2 * 1024 * 1024
ACTIVE_RUN_STATUSES = {"starting", "installing", "running", "restarting"}

limitsRun: Dict[str, int] = {
    "perUser": int(os.environ["MAX_RUNNING_PER_USER"]) if "MAX_RUNNING_PER_USER" in os.environ else 3,
    "total": int(os.environ.get("MAX_RUNNING_TOTAL") or "60"),
}


class Interp:
    def __init__(self, cmd: str, args: List[str], label: str):
        self.cmd = cmd
        self.args = args
        self.label = label


_pythonCache: Optional[Interp] = None
_pythonCheckedAt: float = 0.0
_interp_lock = threading.RLock()


def findPython() -> Optional[Interp]:
    global _pythonCache, _pythonCheckedAt
    with _interp_lock:
        if _pythonCache is not None:
            return _pythonCache
        now_ms = time.time() * 1000.0
        if (now_ms - _pythonCheckedAt) < 30000:
            return None
        _pythonCheckedAt = now_ms
        candidates: List[Tuple[str, List[str]]] = (
            [[sys.executable, []], ["python", []], ["py", ["-3"]], ["python3", []]]
            if IS_WIN
            else [[sys.executable, []], ["python3", []], ["python", []]]
        )
        for cmd, pre in candidates:
            try:
                r = subprocess.run(
                    [cmd, *pre, "-c", "import sys; print(sys.version.split()[0])"],
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    timeout=8.0,
                )
                out = (r.stdout or "").strip()
                if r.returncode == 0 and len(out) >= 3 and out[0].isdigit() and "." in out:
                    _pythonCache = Interp(cmd, pre, out)
                    return _pythonCache
            except Exception:
                continue
        return None


def interpreterFor(lang: str) -> Optional[Interp]:
    if lang == "python":
        return findPython()
    if lang == "node":
        return Interp(shutil.which("node") or "node", [], "node")
    return Interp(shutil.which("php") or "php", [], "php")


ENV_ALLOW = {
    "path", "systemroot", "windir", "temp", "tmp", "tmpdir", "home", "userprofile",
    "lang", "lc_all", "comspec", "pathext", "appdata", "localappdata", "programdata",
    "programfiles", "programfiles(x86)", "number_of_processors", "processor_architecture",
    "ssl_cert_file", "tz", "username", "computername",
}


def buildEnv(uid: str) -> Dict[str, str]:
    env: Dict[str, str] = {}
    for k, v in os.environ.items():
        if k.lower() in ENV_ALLOW:
            env[k] = v
    env["PYTHONUNBUFFERED"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONUTF8"] = "1"
    env["PIP_DISABLE_PIP_VERSION_CHECK"] = "1"
    env["PYTHONPATH"] = internalDir(uid, "site-packages")
    return env


def logPathFor(uid: str, rel: str) -> str:
    h = hashlib.sha1(rel.encode("utf-8")).hexdigest()[:16]
    return str(Path(internalDir(uid, "logs"), f"{h}.log"))


class Proc:
    def __init__(self, uid: str, rel: str, kind: str, keepAlive: bool):
        self.uid = uid
        self.rel = rel
        self.full = str(Path(userDir(uid), *rel.split("/")))
        self.kind = kind
        self.proc: Optional[subprocess.Popen] = None
        self.status: str = "starting"
        self.startedAt: Optional[int] = None
        self.exitCode: Optional[int] = None
        self.restarts: int = 0
        self.quickCrashes: int = 0
        self.keepAlive: bool = keepAlive
        self.stopRequested: bool = False
        self.timer: Optional[threading.Timer] = None
        self.logPath: str = logPathFor(uid, rel)
        self.logSize: int = 0
        self.log_lock = threading.RLock()


procs: Dict[str, Proc] = {}
_procs_lock = threading.RLock()


def run_key_of(uid: str, rel: str) -> str:
    return f"{uid}|{rel}"


def isProcActive(p: Proc) -> bool:
    return p.status in ACTIVE_RUN_STATUSES


def openLog(p: Proc) -> None:
    with p.log_lock:
        Path(p.logPath).parent.mkdir(parents=True, exist_ok=True)
        try:
            p.logSize = os.path.getsize(p.logPath)
        except OSError:
            p.logSize = 0


def logWrite(p: Proc, text: str) -> None:
    if not text:
        return
    with p.log_lock:
        try:
            if not os.path.exists(p.logPath):
                openLog(p)
            if p.logSize > LOG_MAX:
                try:
                    os.replace(p.logPath, p.logPath + ".old")
                except OSError:
                    pass
                p.logSize = 0
            buf = text.encode("utf-8", errors="replace")
            with open(p.logPath, "ab") as f:
                f.write(buf)
                f.flush()
            p.logSize += len(buf)
        except Exception:
            pass


def panelLog(p: Proc, msg: str) -> None:
    logWrite(p, f"[panel] {msg}\n")


def trimIncompleteUtf8(buf: bytes) -> bytes:
    for back in range(1, min(3, len(buf)) + 1):
        b = buf[-back]
        if (b & 0xC0) == 0x80:
            continue
        if b >= 0xC0:
            need = 4 if b >= 0xF0 else (3 if b >= 0xE0 else 2)
            return buf[:-back] if back < need else buf
        return buf
    return buf


def readLog(uid: str, relIn: Any, from_pos: float) -> Dict[str, Any]:
    rel = joinRel(segments(relIn))
    file_path = logPathFor(uid, rel)
    try:
        size = os.path.getsize(file_path)
    except OSError:
        return {"text": "", "offset": 0, "size": 0, "reset": from_pos > 0}

    start = int(from_pos)
    reset = False
    if not (from_pos == from_pos and abs(from_pos) != float("inf")) or start < 0:
        start = max(0, size - 60000)
    elif start > size:
        start = 0
        reset = True

    length = min(size - start, 200000)
    if length <= 0:
        return {"text": "", "offset": start, "size": size, "reset": reset}

    with open(file_path, "rb") as f:
        f.seek(start)
        raw = f.read(length)
    chunk = trimIncompleteUtf8(raw)
    return {
        "text": chunk.decode("utf-8", errors="replace"),
        "offset": start + len(chunk),
        "size": size,
        "reset": reset,
    }


def clearLog(uid: str, relIn: Any) -> None:
    rel = joinRel(segments(relIn))
    with _procs_lock:
        p = procs.get(run_key_of(uid, rel))
    file_path = logPathFor(uid, rel)
    try:
        with open(file_path, "wb"):
            pass
    except OSError:
        pass
    if p is not None:
        with p.log_lock:
            p.logSize = 0


def flagsFile(uid: str) -> str:
    return internalDir(uid, "processes.json")


def readFlags(uid: str) -> Dict[str, Dict[str, bool]]:
    try:
        with open(flagsFile(uid), "r", encoding="utf-8") as f:
            data = json.load(f)
            return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def setFlag(uid: str, rel: str, patch: Dict[str, bool]) -> None:
    if isShuttingDown():
        return
    try:
        all_flags = readFlags(uid)
        cur = {"keepAlive": True, "running": False, **(all_flags.get(rel) or {})}
        cur.update(patch)
        all_flags[rel] = cur
        fpath = flagsFile(uid)
        Path(fpath).parent.mkdir(parents=True, exist_ok=True)
        tmp = fpath + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(all_flags, f, ensure_ascii=False)
        os.replace(tmp, fpath)
    except Exception:
        pass


def dropFlag(uid: str, rel: str) -> None:
    try:
        all_flags = readFlags(uid)
        if rel not in all_flags:
            return
        del all_flags[rel]
        fpath = flagsFile(uid)
        with open(fpath, "w", encoding="utf-8") as f:
            json.dump(all_flags, f, ensure_ascii=False)
    except Exception:
        pass


def killTree(child: subprocess.Popen, force: bool = False) -> None:
    pid = child.pid
    if not pid:
        return
    if IS_WIN:
        try:
            subprocess.Popen(
                ["taskkill", "/pid", str(pid), "/T", "/F"],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
        except Exception:
            pass
        return

    sig = signal.SIGKILL if force else signal.SIGTERM
    try:
        os.killpg(os.getpgid(pid), sig)
    except Exception:
        try:
            child.send_signal(sig)
        except Exception:
            pass

    if not force:
        def _escalate() -> None:
            if child.poll() is None:
                try:
                    os.killpg(os.getpgid(pid), signal.SIGKILL)
                except Exception:
                    try:
                        child.kill()
                    except Exception:
                        pass

        t = threading.Timer(4.0, _escalate)
        t.daemon = True
        t.start()


def findRequirements(p: Proc) -> Optional[str]:
    here = str(Path(p.full).parent / "requirements.txt")
    if os.path.exists(here):
        return here
    root = str(Path(userDir(p.uid)) / "requirements.txt")
    return root if os.path.exists(root) else None


def reqStateFile(uid: str) -> str:
    return internalDir(uid, "requirements-state.json")


def reqHash(file_path: str) -> str:
    with open(file_path, "rb") as f:
        return hashlib.sha1(f.read()).hexdigest()


def needsInstall(uid: str, reqFile: str) -> bool:
    try:
        if not os.path.exists(internalDir(uid, "site-packages")):
            return True
        with open(reqStateFile(uid), "r", encoding="utf-8") as f:
            st = json.load(f)
        return st.get(reqFile) != reqHash(reqFile)
    except Exception:
        return True


def markInstalled(uid: str, reqFile: str) -> None:
    st: Dict[str, str] = {}
    try:
        with open(reqStateFile(uid), "r", encoding="utf-8") as f:
            loaded = json.load(f)
            if isinstance(loaded, dict):
                st = loaded
    except Exception:
        pass
    st[reqFile] = reqHash(reqFile)
    try:
        sf = reqStateFile(uid)
        Path(sf).parent.mkdir(parents=True, exist_ok=True)
        with open(sf, "w", encoding="utf-8") as f:
            json.dump(st, f, ensure_ascii=False)
    except Exception:
        pass


def _finish_proc(p: Proc, status: str) -> None:
    p.proc = None
    p.status = status


def _stream_pipe(p: Proc, pipe: Any) -> None:
    try:
        for chunk in iter(lambda: pipe.read(1024), b""):
            if not chunk:
                break
            logWrite(p, chunk.decode("utf-8", errors="replace"))
    except Exception:
        pass
    finally:
        try:
            pipe.close()
        except Exception:
            pass


def _run_pip_sync(p: Proc, py: Interp, reqFile: str) -> int:
    site = internalDir(p.uid, "site-packages")
    os.makedirs(site, exist_ok=True)
    cmd = [
        py.cmd,
        *py.args,
        "-m",
        "pip",
        "install",
        "--disable-pip-version-check",
        "--no-input",
        "--upgrade",
        "--target",
        site,
        "-r",
        reqFile,
    ]
    kwargs: Dict[str, Any] = {
        "cwd": str(Path(reqFile).parent),
        "env": buildEnv(p.uid),
        "stdin": subprocess.DEVNULL,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.STDOUT,
    }
    if not IS_WIN:
        kwargs["start_new_session"] = True
    try:
        child = subprocess.Popen(cmd, **kwargs)
    except Exception as e:
        panelLog(p, f"pip could not start: {e}")
        return -1
    p.proc = child
    if child.stdout is not None:
        _stream_pipe(p, child.stdout)
    code = child.wait()
    p.proc = None
    return code if code is not None else -1


def _run_script_worker(p: Proc) -> None:
    p.stopRequested = False
    p.exitCode = None
    p.status = "starting"
    lang = RUNNABLE.get(extOf(p.rel))

    if p.kind == "pip":
        py = findPython()
        if not py:
            panelLog(p, "Python was not found on this machine. Install Python 3 and restart the panel.")
            _finish_proc(p, "crashed")
            return
        p.status = "installing"
        panelLog(p, f"Installing packages from {p.rel} ...")
        code = _run_pip_sync(p, py, p.full)
        if p.stopRequested:
            panelLog(p, "Installation stopped.")
            _finish_proc(p, "stopped")
            return
        if code == 0:
            markInstalled(p.uid, p.full)
            panelLog(p, "Packages installed successfully.")
            _finish_proc(p, "stopped")
        else:
            panelLog(p, f"Installation failed (exit code {code}).")
            p.exitCode = code
            _finish_proc(p, "crashed")
        return

    interp = interpreterFor(lang or "")
    if not interp:
        panelLog(p, 'Python was not found on this machine. Install Python 3 (and tick "Add to PATH"), then restart the panel.')
        _finish_proc(p, "crashed")
        setFlag(p.uid, p.rel, {"running": False})
        return

    if lang == "python":
        req = findRequirements(p)
        if req and needsInstall(p.uid, req):
            p.status = "installing"
            panelLog(p, "Installing requirements (first run or requirements changed)...")
            code = _run_pip_sync(p, interp, req)
            if p.stopRequested:
                panelLog(p, "Stopped.")
                _finish_proc(p, "stopped")
                setFlag(p.uid, p.rel, {"running": False})
                return
            if code == 0:
                markInstalled(p.uid, req)
                panelLog(p, "Requirements installed.")
            else:
                panelLog(p, f"Requirements installation failed (exit code {code}). Starting the script anyway.")

    if p.stopRequested:
        _finish_proc(p, "stopped")
        return
    if not os.path.exists(p.full):
        panelLog(p, "The script file no longer exists.")
        _finish_proc(p, "crashed")
        setFlag(p.uid, p.rel, {"running": False})
        return

    args = [interp.cmd, *interp.args, *(["-u"] if lang == "python" else []), os.path.basename(p.full)]
    kwargs: Dict[str, Any] = {
        "cwd": str(Path(p.full).parent),
        "env": buildEnv(p.uid),
        "stdin": subprocess.DEVNULL,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.STDOUT,
    }
    if not IS_WIN:
        kwargs["start_new_session"] = True

    try:
        child = subprocess.Popen(args, **kwargs)
    except FileNotFoundError:
        panelLog(p, f'"{interp.cmd}" is not installed on this machine.')
        _finish_proc(p, "crashed")
        setFlag(p.uid, p.rel, {"running": False})
        return
    except Exception as e:
        panelLog(p, f"Failed to start: {e}")
        _finish_proc(p, "crashed")
        return

    p.proc = child
    p.status = "running"
    p.startedAt = int(time.time() * 1000)
    panelLog(p, f"Started {p.rel} (PID {child.pid})")

    if child.stdout is not None:
        _stream_pipe(p, child.stdout)

    code = child.wait()
    ran_ms = int(time.time() * 1000) - (p.startedAt or int(time.time() * 1000))
    p.proc = None
    p.exitCode = code
    panelLog(p, f"Process exited (code {code}) after {round(ran_ms / 1000)}s")

    if isShuttingDown():
        p.status = "stopped"
        return
    if p.stopRequested or code == 0:
        p.status = "stopped"
        setFlag(p.uid, p.rel, {"running": False})
        return

    p.status = "crashed"
    if not p.keepAlive:
        setFlag(p.uid, p.rel, {"running": False})
        return

    p.quickCrashes = 0 if ran_ms > 60000 else p.quickCrashes + 1
    if p.quickCrashes > 8:
        panelLog(p, "The script keeps crashing right after it starts. Auto-restart has been turned off.")
        setFlag(p.uid, p.rel, {"running": False})
        return

    delay_sec = min(30.0, 1.0 * (2 ** min(p.quickCrashes, 5)))
    panelLog(p, f"Restarting in {round(delay_sec)}s ...")
    p.status = "restarting"

    def _scheduled_restart() -> None:
        p.timer = None
        if p.stopRequested or isShuttingDown():
            p.status = "stopped"
            return
        p.restarts += 1
        threading.Thread(target=_run_script_worker, args=(p,), daemon=True).start()

    timer = threading.Timer(delay_sec, _scheduled_restart)
    timer.daemon = True
    p.timer = timer
    timer.start()


def validateRunnable(uid: str, relIn: Any) -> Tuple[str, str]:
    segs = segments(relIn)
    if not segs:
        raise WsError(400, "Invalid path")
    rel = joinRel(segs)
    lang = RUNNABLE.get(extOf(rel))
    if not lang:
        raise WsError(400, "Only .py, .js and .php files can be run")
    full = str(Path(userDir(uid), *segs))
    try:
        st = os.lstat(full)
    except OSError:
        raise WsError(404, "File not found")
    if not ((st.st_mode & 0o170000) == 0o100000):
        raise WsError(400, "This is not a file")
    return rel, lang


def countActive(uid: str) -> int:
    n = 0
    with _procs_lock:
        for p in procs.values():
            if p.uid == uid and p.kind == "script" and isProcActive(p):
                n += 1
    return n


def rssKb(pid: Optional[int]) -> Optional[int]:
    if not pid or IS_WIN:
        return None
    try:
        with open(f"/proc/{pid}/status", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    parts = line.split()
                    if len(parts) >= 2 and parts[1].isdigit():
                        return int(parts[1])
        return None
    except Exception:
        return None


def procInfoDict(p: Proc) -> Dict[str, Any]:
    pid = p.proc.pid if p.proc is not None else None
    now_ms = int(time.time() * 1000)
    uptime = (now_ms - p.startedAt) if (p.status == "running" and p.startedAt) else 0
    return {
        "path": p.rel,
        "status": p.status,
        "pid": pid,
        "startedAt": p.startedAt,
        "uptime": uptime,
        "restarts": p.restarts,
        "keepAlive": p.keepAlive,
        "exitCode": p.exitCode,
        "memoryKb": rssKb(pid),
        "kind": p.kind,
    }


def startScript(uid: str, relIn: Any, opts: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    opts = opts or {}
    rel, _ = validateRunnable(uid, relIn)
    key = run_key_of(uid, rel)
    with _procs_lock:
        existing = procs.get(key)
        if existing and isProcActive(existing):
            raise WsError(409, "This script is already running")

        is_admin = (getDoc("users", uid) or {}).get("role") == "admin"
        if not is_admin and limitsRun["perUser"] > 0 and countActive(uid) >= limitsRun["perUser"]:
            raise WsError(429, f"You can run up to {limitsRun['perUser']} scripts at the same time. Stop one first.")

        total = sum(1 for p in procs.values() if isProcActive(p))
        if total >= limitsRun["total"]:
            raise WsError(503, "The server is busy right now. Try again in a moment.")

        saved = readFlags(uid).get(rel) or {}
        keep_alive = opts["keepAlive"] if opts.get("keepAlive") is not None else saved.get("keepAlive", True)
        p = Proc(uid=uid, rel=rel, kind="script", keepAlive=bool(keep_alive))
        if existing:
            p.restarts = existing.restarts
        procs[key] = p

    setFlag(uid, rel, {"running": True, "keepAlive": bool(keep_alive)})
    panelLog(p, "----------------------------------------")
    threading.Thread(target=_run_script_worker, args=(p,), daemon=True).start()
    return procInfoDict(p)


def installRequirements(uid: str, relIn: Any) -> Dict[str, Any]:
    segs = segments(relIn)
    rel = joinRel(segs)
    if not rel.lower().endswith(".txt"):
        raise WsError(400, "Choose a requirements .txt file")
    full = str(Path(userDir(uid), *segs))
    if not os.path.exists(full):
        raise WsError(404, "File not found")
    key = run_key_of(uid, rel)
    with _procs_lock:
        existing = procs.get(key)
        if existing and isProcActive(existing):
            raise WsError(409, "Already installing")
        p = Proc(uid=uid, rel=rel, kind="pip", keepAlive=False)
        procs[key] = p
    threading.Thread(target=_run_script_worker, args=(p,), daemon=True).start()
    return procInfoDict(p)


def stopScript(uid: str, relIn: Any) -> None:
    rel = joinRel(segments(relIn))
    with _procs_lock:
        p = procs.get(run_key_of(uid, rel))
    if not p:
        setFlag(uid, rel, {"running": False})
        return
    p.stopRequested = True
    if p.timer is not None:
        p.timer.cancel()
        p.timer = None
    setFlag(uid, rel, {"running": False})
    if p.proc is not None:
        killTree(p.proc)
    elif p.status in ("restarting", "crashed"):
        p.status = "stopped"
        panelLog(p, "Stopped.")


async def restartScript(uid: str, relIn: Any) -> Dict[str, Any]:
    rel = joinRel(segments(relIn))
    stopScript(uid, rel)
    with _procs_lock:
        p = procs.get(run_key_of(uid, rel))
    for _ in range(60):
        if p is None or not isProcActive(p):
            break
        await asyncio.sleep(0.1)
    return startScript(uid, rel)


def setKeepAlive(uid: str, relIn: Any, value: bool) -> None:
    rel = joinRel(segments(relIn))
    with _procs_lock:
        p = procs.get(run_key_of(uid, rel))
    if p is not None:
        p.keepAlive = value
    setFlag(uid, rel, {"keepAlive": value})


def stopPrefix(uid: str, segs: List[str]) -> None:
    rel = joinRel(segs)
    with _procs_lock:
        matching = [
            p.rel
            for p in procs.values()
            if p.uid == uid and (p.rel == rel or p.rel.startswith(rel + "/"))
        ]
    for r in matching:
        stopScript(uid, r)
        dropFlag(uid, r)


def listProcesses(uid: str) -> List[Dict[str, Any]]:
    out: Dict[str, Dict[str, Any]] = {}
    for rel, f in readFlags(uid).items():
        full = str(Path(userDir(uid), *rel.split("/")))
        if not os.path.exists(full):
            dropFlag(uid, rel)
            continue
        out[rel] = {
            "path": rel,
            "status": "stopped",
            "pid": None,
            "startedAt": None,
            "uptime": 0,
            "restarts": 0,
            "keepAlive": f.get("keepAlive", True),
            "exitCode": None,
            "memoryKb": None,
            "kind": "script",
        }

    with _procs_lock:
        for key, p in list(procs.items()):
            if p.uid != uid:
                continue
            file_exists = os.path.exists(p.full)
            if not isProcActive(p) and (p.kind == "pip" or not file_exists):
                if not file_exists:
                    procs.pop(key, None)
                continue
            out[p.rel] = procInfoDict(p)

    order = {"running": 0, "installing": 1, "starting": 1, "restarting": 2, "crashed": 3, "stopped": 4}
    vals = list(out.values())
    vals.sort(key=lambda a: (order.get(a["status"], 9), a["path"]))
    return vals


def listAllActive() -> List[Dict[str, Any]]:
    out: List[Dict[str, Any]] = []
    with _procs_lock:
        for p in procs.values():
            if not isProcActive(p):
                continue
            rec = authByUid.get(p.uid)
            username = (rec.email.split("@")[0]) if rec and "@" in rec.email else (rec.email if rec else "")
            out.append({**procInfoDict(p), "uid": p.uid, "username": username})
    return out


def restoreOnBoot() -> None:
    delay = 0.0
    for uid in list(authByUid.keys()):
        prof = getDoc("users", uid)
        if prof and prof.get("isBanned"):
            continue
        for rel, f in readFlags(uid).items():
            if not f.get("running") or not f.get("keepAlive"):
                continue
            delay += 0.7

            def _restore_one(u: str = uid, r: str = rel) -> None:
                try:
                    startScript(u, r, {"keepAlive": True})
                    print(f"[runner] restored {r}")
                except Exception as e:
                    print(f"[runner] could not restore {r}: {e}")

            t = threading.Timer(delay, _restore_one)
            t.daemon = True
            t.start()


def _runner_shutdown() -> None:
    children: List[subprocess.Popen] = []
    with _procs_lock:
        for p in procs.values():
            p.stopRequested = True
            if p.timer is not None:
                p.timer.cancel()
                p.timer = None
            if p.proc is not None:
                children.append(p.proc)
                killTree(p.proc)
    if children and not IS_WIN:
        time.sleep(1.5)
        for c in children:
            if c.poll() is None:
                killTree(c, True)


onShutdown(_runner_shutdown)


# ==============================================================================
# 9. روابط المشاركة الآمنة (share_links)
# ==============================================================================

SHARE_FILE = str(Path(DATA_DIR) / "share-links.json")
_share_records: Optional[List[Dict[str, Any]]] = None
_share_lock = asyncio.Lock()
SHARE_TOKEN_RE = re.compile(r"^[A-Za-z0-9_-]{40,60}$")


def _shares_load_sync() -> List[Dict[str, Any]]:
    global _share_records
    if _share_records is not None:
        return _share_records
    try:
        with open(SHARE_FILE, "r", encoding="utf-8") as f:
            parsed = json.load(f)
        if isinstance(parsed, list):
            _share_records = [
                x
                for x in parsed
                if isinstance(x, dict) and isinstance(x.get("token"), str) and isinstance(x.get("uid"), str)
            ]
        else:
            _share_records = []
    except FileNotFoundError:
        _share_records = []
    except Exception as e:
        print(f"[share-links] Could not read link store: {e}", file=sys.stderr)
        _share_records = []
    return _share_records


async def loadShares() -> List[Dict[str, Any]]:
    return await asyncio.to_thread(_shares_load_sync)


def _shares_save_sync() -> None:
    recs = _shares_load_sync()
    data = json.dumps(recs, ensure_ascii=False, indent=2)
    Path(DATA_DIR).mkdir(parents=True, exist_ok=True)
    temp = f"{SHARE_FILE}.{secrets.token_hex(5)}.tmp"
    with open(temp, "w", encoding="utf-8") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    try:
        os.chmod(temp, 0o600)
    except OSError:
        pass
    os.replace(temp, SHARE_FILE)


async def serializedShareSave() -> None:
    async with _share_lock:
        await asyncio.to_thread(_shares_save_sync)


async def createShare(uid: str, filePath: Any, expiresInHours: Any) -> Dict[str, Any]:
    file_info = await ws_raw_file(uid, filePath)
    if (
        isinstance(expiresInHours, (int, float))
        and not isinstance(expiresInHours, bool)
        and (expiresInHours == expiresInHours)
        and abs(expiresInHours) != float("inf")
    ):
        hours = int(expiresInHours)
    else:
        hours = 168
    if hours < 1 or hours > 720:
        raise WsError(400, "مدة الرابط يجب أن تكون بين ساعة و30 يوماً")

    token = base64.urlsafe_b64encode(secrets.token_bytes(32)).decode("ascii").rstrip("=")
    now_ms = int(time.time() * 1000)
    item: Dict[str, Any] = {
        "token": token,
        "uid": uid,
        "path": str(filePath),
        "createdAt": now_ms,
        "expiresAt": now_ms + hours * 60 * 60 * 1000,
        "downloads": 0,
    }
    recs = await loadShares()
    recs.append(item)
    await serializedShareSave()
    return {
        "token": token,
        "url": f"/s/{token}",
        "name": file_info["name"],
        "size": file_info["size"],
        "expiresAt": item["expiresAt"],
    }


async def listShares(uid: str) -> List[Dict[str, Any]]:
    now_ms = int(time.time() * 1000)
    recs = await loadShares()
    out: List[Dict[str, Any]] = []
    for x in recs:
        if x.get("uid") != uid:
            continue
        revoked_at = x.get("revokedAt")
        expires_at = int(x.get("expiresAt", 0))
        if revoked_at:
            status = "revoked"
        elif expires_at <= now_ms:
            status = "expired"
        else:
            status = "active"
        out.append(
            {
                "token": x["token"],
                "path": x.get("path", ""),
                "url": f"/s/{x['token']}",
                "createdAt": x.get("createdAt", 0),
                "expiresAt": expires_at,
                "downloads": x.get("downloads", 0),
                "status": status,
            }
        )
    out.sort(key=lambda b: b.get("createdAt", 0), reverse=True)
    return out


async def revokeShare(uid: str, token: Any) -> None:
    if not isinstance(token, str) or len(token) < 20 or len(token) > 100:
        raise WsError(400, "رابط غير صالح")
    recs = await loadShares()
    item = next((x for x in recs if x.get("token") == token and x.get("uid") == uid), None)
    if not item:
        raise WsError(404, "الرابط غير موجود")
    item["revokedAt"] = int(time.time() * 1000)
    await serializedShareSave()


async def resolveShare(token: str) -> Dict[str, Any]:
    if not SHARE_TOKEN_RE.match(token):
        raise WsError(404, "الرابط غير موجود")
    recs = await loadShares()
    item = next((x for x in recs if x.get("token") == token), None)
    now_ms = int(time.time() * 1000)
    if not item or item.get("revokedAt") or int(item.get("expiresAt", 0)) <= now_ms:
        raise WsError(404, "الرابط غير متاح أو انتهت صلاحيته")
    file_info = await ws_raw_file(item["uid"], item["path"])
    item["downloads"] = int(item.get("downloads", 0)) + 1
    await serializedShareSave()
    return {**file_info, "token": token}


# ==============================================================================
# 10. المصادقة وقاعدة البيانات والصلاحيات والتوقيتات (api & Timestamp)
# ==============================================================================


class Timestamp:
    def __init__(self, ms: float) -> None:
        self._ms = float(ms)

    def to_date(self) -> dt_datetime:
        return dt_datetime.fromtimestamp(self._ms / 1000.0, tz=timezone.utc)

    def to_millis(self) -> float:
        return self._ms

    @property
    def seconds(self) -> int:
        return int(self._ms // 1000)

    @property
    def nanoseconds(self) -> int:
        return int((self._ms % 1000) * 1_000_000)

    @classmethod
    def now(cls) -> "Timestamp":
        return cls(time.time() * 1000.0)

    @classmethod
    def from_date(cls, dt: dt_datetime) -> "Timestamp":
        return cls(dt.timestamp() * 1000.0)

    @classmethod
    def from_millis(cls, ms: float) -> "Timestamp":
        return cls(ms)


def server_timestamp() -> Dict[str, str]:
    return {"__sv": "ts"}


class ApiRequest:
    def __init__(
        self,
        method: str,
        path: str,
        body: Any = None,
        authorization: Optional[str] = None,
        ip: Optional[str] = None,
    ):
        self.method = method
        self.path = path
        self.body = body
        self.authorization = authorization
        self.ip = ip


class ApiResponse:
    def __init__(self, status: int, body: Any):
        self.status = status
        self.body = body


def api_ok(body: Any = None) -> ApiResponse:
    return ApiResponse(200, {} if body is None else body)


def api_fail(status: int, code: str, message: str) -> ApiResponse:
    return ApiResponse(status, {"error": {"code": code, "message": message}})


def loadSecret() -> str:
    env_secret = os.environ.get("SESSION_SECRET")
    if env_secret:
        return env_secret
    secret_file = Path(DATA_DIR) / "secret.key"
    try:
        return secret_file.read_text(encoding="utf-8").strip()
    except Exception:
        s = secrets.token_hex(32)
        Path(DATA_DIR).mkdir(parents=True, exist_ok=True)
        with open(secret_file, "w", encoding="utf-8") as f:
            f.write(s)
        try:
            os.chmod(str(secret_file), 0o600)
        except OSError:
            pass
        return s


SESSION_SECRET: str = loadSecret()
os.environ.pop("SESSION_SECRET", None)
TOKEN_TTL_MS: int = 30 * 24 * 60 * 60 * 1000


def _b64url_encode(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).decode("ascii").rstrip("=")


def _b64url_decode(s: str) -> bytes:
    pad = "=" * ((4 - len(s) % 4) % 4)
    return base64.urlsafe_b64decode((s + pad).encode("ascii"))


def signToken(uid: str) -> str:
    exp_ms = int(time.time() * 1000) + TOKEN_TTL_MS
    payload = _b64url_encode(json.dumps({"u": uid, "e": exp_ms}, separators=(",", ":")).encode("utf-8"))
    sig = _b64url_encode(
        hmac.new(SESSION_SECRET.encode("utf-8"), payload.encode("ascii"), hashlib.sha256).digest()
    )
    return f"{payload}.{sig}"


def verifyToken(token: str) -> Optional[str]:
    parts = token.split(".")
    if len(parts) != 2 or not parts[0] or not parts[1]:
        return None
    payload, sig = parts
    expected = _b64url_encode(
        hmac.new(SESSION_SECRET.encode("utf-8"), payload.encode("ascii"), hashlib.sha256).digest()
    )
    if not hmac.compare_digest(sig.encode("ascii"), expected.encode("ascii")):
        return None
    try:
        parsed = json.loads(_b64url_decode(payload).decode("utf-8"))
        u = parsed.get("u")
        e = parsed.get("e")
        if not isinstance(u, str) or not isinstance(e, (int, float)) or isinstance(e, bool):
            return None
        if e < int(time.time() * 1000):
            return None
        return u if u in authByUid else None
    except Exception:
        return None


def uidFromHeader(header: Optional[str]) -> Optional[str]:
    if not header or not header.startswith("Bearer "):
        return None
    return verifyToken(header[7:])


def _scrypt_sync(pw: str, salt: str) -> bytes:
    return hashlib.scrypt(pw.encode("utf-8"), salt=salt.encode("utf-8"), n=16384, r=8, p=1, dklen=64)


async def run_scrypt(pw: str, salt: str) -> bytes:
    return await asyncio.to_thread(_scrypt_sync, pw, salt)


async def checkPassword(rec: Optional[AuthRecord], password: str) -> bool:
    salt = rec.salt if rec and rec.salt else ("x" * 32)
    key = await run_scrypt(password, salt)
    if rec is None:
        return False
    try:
        stored = bytes.fromhex(rec.hash)
    except ValueError:
        return False
    return len(stored) == len(key) and hmac.compare_digest(stored, key)


_auth_attempts: Dict[str, Dict[str, Any]] = {}
_auth_attempts_lock = threading.RLock()


def hitAttempt(key: str, max_attempts: int, windowMs: int, consume: bool = True) -> bool:
    now_ms = time.time() * 1000.0
    with _auth_attempts_lock:
        a = _auth_attempts.get(key)
        if not a or a["reset"] < now_ms:
            a = {"count": 0, "reset": now_ms + windowMs}
            _auth_attempts[key] = a
        if a["count"] >= max_attempts:
            return False
        if consume:
            a["count"] += 1
        return True


def _clear_attempt(key: str) -> None:
    with _auth_attempts_lock:
        _auth_attempts.pop(key, None)


def _attempts_cleanup_loop() -> None:
    while True:
        time.sleep(600.0)
        now_ms = time.time() * 1000.0
        with _auth_attempts_lock:
            for k in [k for k, v in _auth_attempts.items() if v["reset"] < now_ms]:
                _auth_attempts.pop(k, None)


threading.Thread(target=_attempts_cleanup_loop, daemon=True).start()

EMAIL_RE = re.compile(r"^[a-z0-9._-]{3,32}@[a-z0-9.-]+\.[a-z]{2,}$")
SEG_RE = re.compile(r"^[A-Za-z0-9_-]{1,128}$")
PLAN_RE = re.compile(r"^[a-z0-9_-]{2,40}$", re.IGNORECASE)
DATA_URL_RE = re.compile(r"^data:image/(png|jpeg|webp);base64,")


def publicUser(r: AuthRecord) -> Dict[str, Any]:
    return {
        "uid": r.uid,
        "email": r.email,
        "displayName": r.displayName,
        "photoURL": r.photoURL,
    }


def _is_number(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and (v == v) and abs(v) != float("inf")


def defaultBalance() -> Union[int, float]:
    g = getDoc("config", "global") or {}
    v = g.get("defaultBalance")
    if _is_number(v) and v >= 0:
        return v
    return 0


def resolveSentinels(v: Any) -> Any:
    if isinstance(v, list):
        return [resolveSentinels(x) for x in v]
    if isinstance(v, dict):
        if v.get("__sv") == "ts":
            return {"__ts": int(time.time() * 1000)}
        out: Doc = {}
        for k, x in v.items():
            if x is not None:
                out[k] = resolveSentinels(x)
        return out
    return v


def isPlainObject(v: Any) -> bool:
    return isinstance(v, dict) and "__ts" not in v


def deepMerge(base: Doc, patch: Doc) -> Doc:
    out: Doc = copy.deepcopy(base)
    for k, v in patch.items():
        if isPlainObject(v) and isPlainObject(out.get(k)):
            out[k] = deepMerge(out[k], v)
        else:
            out[k] = copy.deepcopy(v)
    return out


class Ctx:
    def __init__(self, uid: Optional[str], isAdmin: bool, banned: bool):
        self.uid = uid
        self.isAdmin = isAdmin
        self.banned = banned


def ctxFor(uid: Optional[str]) -> Ctx:
    if not uid:
        return Ctx(None, False, False)
    u = getDoc("users", uid) or {}
    return Ctx(uid, u.get("role") == "admin", bool(u.get("isBanned")))


SUBS = ["files", "databases", "backups"]


def splitPath(p: Any) -> Optional[List[str]]:
    if not isinstance(p, str):
        return None
    segs = p.split("/")
    if segs and all(SEG_RE.match(s) for s in segs):
        return segs
    return None


def ownsServer(ctx: Ctx, serverId: str) -> bool:
    if not ctx.uid:
        return False
    if ctx.isAdmin:
        return True
    srv = getDoc("servers", serverId)
    return bool(srv and srv.get("ownerId") == ctx.uid)


def canRead(segs: List[str], doc: Optional[Doc], ctx: Ctx) -> bool:
    root = segs[0]
    if root == "config":
        return (len(segs) == 2 and segs[1] == "global") or ctx.isAdmin
    if not ctx.uid:
        return False
    if ctx.banned and not (root == "users" and len(segs) >= 2 and segs[1] == ctx.uid):
        return False
    if ctx.isAdmin:
        return True
    if root == "users":
        return len(segs) == 2 and segs[1] == ctx.uid
    if root == "servers":
        if len(segs) == 2:
            return bool(doc and doc.get("ownerId") == ctx.uid)
        if len(segs) == 4 and segs[2] in SUBS:
            return ownsServer(ctx, segs[1])
        return False
    if root in ("rechargeRequests", "activities"):
        return len(segs) == 2 and bool(doc and doc.get("uid") == ctx.uid)
    return False


class WriteResult:
    def __init__(self, ok_flag: bool, data: Optional[Doc] = None, msg: str = "غير مسموح"):
        self.ok = ok_flag
        self.data = data or {}
        self.msg = msg


def denyWrite(msg: str = "غير مسموح") -> WriteResult:
    return WriteResult(False, None, msg)


LANGS_ALLOWED = ["python", "javascript", "php"]
SERVER_STATUSES = ["running", "stopped", "starting", "error", "suspended"]
PLANS_LIST = ["free", "premium", "unlimited"]


def validPlan(value: Any) -> bool:
    return isinstance(value, str) and (value in PLANS_LIST or bool(PLAN_RE.match(value)))


def _parse_expiry_ms(raw: Any) -> float:
    if isinstance(raw, dict) and "__ts" in raw:
        raw = raw["__ts"]
    if raw is None:
        return 0.0
    if isinstance(raw, (int, float)) and not isinstance(raw, bool):
        return float(raw)
    if isinstance(raw, str):
        try:
            dt = datetime.datetime.fromisoformat(raw.replace("Z", "+00:00"))
            return dt.timestamp() * 1000.0
        except Exception:
            return 0.0
    return 0.0


def validateServer(d: Doc) -> Optional[str]:
    if not isinstance(d.get("ownerId"), str):
        return "ownerId مطلوب"
    if not isinstance(d.get("name"), str) or not len(d["name"]) or len(d["name"]) > 50:
        return "اسم السيرفر غير صالح"
    if d.get("language") not in LANGS_ALLOWED:
        return "اللغة غير مدعومة"
    if d.get("status") not in SERVER_STATUSES:
        return "الحالة غير صالحة"
    if not validPlan(d.get("plan")):
        return "الخطة غير صالحة"
    return None


def checkWrite(
    op: str,
    segs: List[str],
    old: Optional[Doc],
    incoming: Doc,
    merge: bool,
    ctx: Ctx,
) -> WriteResult:
    if not ctx.uid:
        return denyWrite("يجب تسجيل الدخول")
    if ctx.banned and not ctx.isAdmin:
        return denyWrite("الحساب محظور")

    root = segs[0]
    base: Doc = (
        {}
        if op == "delete"
        else (deepMerge(old, incoming) if (op == "update" or merge) and old else copy.deepcopy(incoming))
    )

    if op == "update" and not old:
        return denyWrite("المستند غير موجود")

    if root == "config":
        return WriteResult(True, base) if ctx.isAdmin else denyWrite()

    if root == "users" and len(segs) == 2:
        doc_id = segs[1]
        if op == "delete":
            return WriteResult(True, base) if ctx.isAdmin else denyWrite()
        if not ctx.isAdmin and doc_id != ctx.uid:
            return denyWrite()
        if "uid" in base and base["uid"] != doc_id:
            return denyWrite("uid غير صحيح")
        if isinstance(base.get("email"), str) and not EMAIL_RE.match(base["email"]):
            return denyWrite("بريد غير صالح")
        if "plan" in base and not validPlan(base["plan"]):
            return denyWrite("الخطة غير صالحة")
        if "serverCount" in base and not (_is_number(base["serverCount"]) and base["serverCount"] >= 0):
            return denyWrite("serverCount غير صالح")

        if not ctx.isAdmin:
            if not old:
                base["role"] = "user"
                base["plan"] = "free"
                base["balance"] = defaultBalance()
                base.pop("isBanned", None)
            else:
                base["role"] = old.get("role") if old.get("role") is not None else "user"
                base["plan"] = old.get("plan") if old.get("plan") is not None else "free"
                if "isBanned" not in old:
                    base.pop("isBanned", None)
                else:
                    base["isBanned"] = old["isBanned"]
                ob = old.get("balance") if _is_number(old.get("balance")) else 0
                base["balance"] = min(base["balance"], ob) if _is_number(base.get("balance")) else ob
        return WriteResult(True, base)

    if root == "servers" and len(segs) == 2:
        if op == "delete":
            if old and (ctx.isAdmin or old.get("ownerId") == ctx.uid):
                return WriteResult(True, base)
            return denyWrite()
        if op == "set" and not old:
            if base.get("ownerId") != ctx.uid:
                return denyWrite("ownerId غير صحيح")
            if not ctx.isAdmin:
                profile = getDoc("users", ctx.uid) or {}
                sub = profile.get("subscription") if isinstance(profile.get("subscription"), dict) else None
                sub_expiry = _parse_expiry_ms(sub.get("expiresAt")) if sub else 0.0
                active_sub = bool(sub and sub.get("status") == "active" and sub_expiry > (time.time() * 1000.0))
                free_limit = float((getDoc("config", "global") or {}).get("maxFreeServers") or 1)
                server_limit = float(sub.get("serverLimit") or 1) if (active_sub and sub) else free_limit
                owned_count = sum(1 for _, srv in listDocs("servers") if srv.get("ownerId") == ctx.uid)
                if owned_count >= server_limit:
                    return denyWrite(f"وصلت للحد الأقصى المسموح به في اشتراكك ({int(server_limit)} خادم)")
                if base.get("plan") == "premium" and not active_sub and str(profile.get("plan") or "free") not in PLANS_LIST:
                    return denyWrite("الخطة الحالية لا تسمح بإنشاء هذا الخادم")
                if active_sub and sub:
                    base["plan"] = "premium"
                    base["expiresAt"] = sub.get("expiresAt")
                    base["ramLimitMb"] = float(sub.get("ramMb") or 512)
                    base["cpuLimitCores"] = float(sub.get("cpuCores") or 0.5)
                    base["storageLimitGb"] = float(sub.get("storageGb") or 1)
                    base["projectLimit"] = float(sub.get("projectLimit") or 1)
        else:
            if not old or not (ctx.isAdmin or old.get("ownerId") == ctx.uid):
                return denyWrite()
            if base.get("ownerId") != old.get("ownerId"):
                return denyWrite("لا يمكن تغيير المالك")

        err = validateServer(base)
        return denyWrite(err) if err else WriteResult(True, base)

    if root == "servers" and len(segs) == 4 and segs[2] in SUBS:
        if not ownsServer(ctx, segs[1]) or not getDoc("servers", segs[1]):
            return denyWrite()
        if op == "delete":
            return WriteResult(True, base)
        if segs[2] == "files":
            if (
                not isinstance(base.get("serverId"), str)
                or not isinstance(base.get("name"), str)
                or not len(base["name"])
                or len(base["name"]) > 100
                or not isinstance(base.get("content"), str)
                or len(base["content"]) >= 1048576
                or not isinstance(base.get("path"), str)
            ):
                return denyWrite("بيانات الملف غير صالحة")
        return WriteResult(True, base)

    if root == "rechargeRequests" and len(segs) == 2:
        if ctx.isAdmin:
            return WriteResult(True, base)
        if op != "set" or old or base.get("uid") != ctx.uid:
            return denyWrite()
        amt = base.get("amount")
        if not _is_number(amt) or amt <= 0 or amt > 10000000:
            return denyWrite("المبلغ غير صالح")
        tg_val = base.get("telegram")
        if not isinstance(tg_val, str) or len(re.sub(r"^@", "", tg_val).strip()) < 3 or len(tg_val) > 40:
            return denyWrite("يوزر تيليجرام غير صالح")
        shot = base.get("screenshotDataUrl")
        if not isinstance(shot, str) or not DATA_URL_RE.match(shot) or len(shot) > 3 * 1024 * 1024:
            return denyWrite("إثبات التحويل غير صالح أو حجمه كبير")

        cfg = getDoc("config", "global") or {}
        pay_methods = cfg.get("paymentMethods") if isinstance(cfg.get("paymentMethods"), list) else []
        method = next(
            (m for m in pay_methods if isinstance(m, dict) and m.get("id") == base.get("methodId") and m.get("enabled")),
            None,
        )
        if not method:
            return denyWrite("وسيلة الدفع غير متاحة")

        base["methodName"] = str(method.get("name") or "")[:80]
        base["methodAccount"] = str(method.get("account") or "")[:160]
        base["methodNetwork"] = str(method.get("network") or "")[:40]
        base["currency"] = str(base.get("currency") or "EGP")[:8]

        if base.get("planId"):
            plans_list = cfg.get("plans") if isinstance(cfg.get("plans"), list) else []
            plan = next(
                (p for p in plans_list if isinstance(p, dict) and p.get("id") == base.get("planId") and p.get("enabled")),
                None,
            )
            if not plan:
                return denyWrite("الخطة غير متاحة")
            if float(plan.get("price", 0)) != float(amt) or str(plan.get("currency", "")) != base["currency"]:
                return denyWrite("قيمة الخطة تغيرت، حدّث الصفحة وأعد الطلب")
            base["planName"] = str(plan.get("name") or "")[:80]
            base["planSnapshot"] = plan
        else:
            base["planId"] = ""
            base["planName"] = ""
            base["planSnapshot"] = None

        base["status"] = "pending"
        base["createdAt"] = {"__ts": int(time.time() * 1000)}
        return WriteResult(True, base)

    if root == "activities" and len(segs) == 2:
        if ctx.isAdmin:
            return WriteResult(True, base)
        if op == "set" and not old and ("uid" not in base or base.get("uid") == ctx.uid):
            return WriteResult(True, base)
        return denyWrite()

    return denyWrite()


def normVal(v: Any) -> Any:
    if isinstance(v, dict) and "__ts" in v:
        return v["__ts"]
    return v


def cmpVals(a: Any, b: Any) -> int:
    na = normVal(a)
    nb = normVal(b)
    if na == nb:
        return 0
    try:
        return -1 if na < nb else 1
    except TypeError:
        sa, sb = str(na), str(nb)
        return -1 if sa < sb else (1 if sa > sb else 0)


def matchesWhere(doc: Doc, w: Dict[str, Any]) -> bool:
    field_name = w.get("field")
    op = w.get("op")
    if not isinstance(field_name, str) or field_name not in doc:
        return False
    v = normVal(doc[field_name])
    t = normVal(w.get("value"))
    if op == "==":
        return v == t
    if op == "!=":
        return v != t
    if op == "<":
        try:
            return v < t
        except TypeError:
            return False
    if op == "<=":
        try:
            return v <= t
        except TypeError:
            return False
    if op == ">":
        try:
            return v > t
        except TypeError:
            return False
    if op == ">=":
        try:
            return v >= t
        except TypeError:
            return False
    if op == "in":
        return isinstance(t, list) and v in t
    if op == "not-in":
        return isinstance(t, list) and v not in t
    if op == "array-contains":
        return isinstance(doc[field_name], list) and t in doc[field_name]
    return False


async def ensure_admin_account() -> None:
    admin_user = os.environ.get("ADMIN_USERNAME", "admin").strip().lower()
    admin_pass = os.environ.get("ADMIN_PASSWORD", "admin123456")
    admin_email = username_to_email(admin_user)
    if admin_email not in authByEmail:
        salt = secrets.token_hex(16)
        hashed = (await run_scrypt(admin_pass, salt)).hex()
        rec = AuthRecord(
            uid=genId(),
            email=admin_email,
            displayName=admin_user,
            photoURL="",
            salt=salt,
            hash=hashed,
            createdAt=int(time.time() * 1000),
        )
        saveAuth(rec)
    rec = authByEmail[admin_email]
    if getDoc("users", rec.uid) is None:
        putDoc(
            "users",
            rec.uid,
            {
                "uid": rec.uid,
                "email": admin_email,
                "displayName": admin_user,
                "photoURL": "",
                "plan": Plan.UNLIMITED.value,
                "serverCount": 0,
                "balance": 0,
                "role": "admin",
                "createdAt": {"__ts": int(time.time() * 1000)},
            },
        )
    if getDoc("config", "global") is None:
        putDoc(
            "config",
            "global",
            {
                "isSiteClosed": False,
                "premiumPlanPrice": 300,
                "allowFreePlans": True,
                "allowPremiumPlans": True,
                "exemptedEmails": [],
                "siteName": BRAND_NAME,
                "maintenanceMessage": "",
                "announcement": "",
                "defaultBalance": 0,
                "maxFreeServers": 1,
                "plans": [],
                "paymentMethods": [],
            },
        )


async def handleApi(req: ApiRequest) -> ApiResponse:
    route = req.path.rstrip("/") or "/"
    body: Dict[str, Any] = req.body if isinstance(req.body, dict) else {}
    if req.method.upper() != "POST" and not (req.method.upper() == "GET" and route == "/api/auth/me"):
        return api_fail(405, "method-not-allowed", "الطريقة غير مسموحة")

    try:
        if route == "/api/auth/register":
            raw_email = str(body.get("email") or "").strip().lower()
            email = username_to_email(raw_email)
            password = str(body.get("password") or "")
            default_display = email.split("@")[0] if "@" in email else email
            displayName = str(body.get("displayName") or default_display).strip()[:50]

            if not EMAIL_RE.match(email):
                return api_fail(400, "auth/invalid-email", "اسم المستخدم غير صالح")
            if len(password) < 6 or len(password) > 128:
                return api_fail(400, "auth/weak-password", "كلمة المرور يجب أن تكون 6 أحرف على الأقل")
            if not hitAttempt(f"reg|{req.ip}", 10, 60 * 60 * 1000):
                return api_fail(429, "auth/too-many-requests", "محاولات كثيرة، حاول لاحقاً")
            if email in authByEmail:
                return api_fail(409, "auth/email-already-in-use", "اسم المستخدم مستخدم")

            salt = secrets.token_hex(16)
            hashed = (await run_scrypt(password, salt)).hex()
            if email in authByEmail:
                return api_fail(409, "auth/email-already-in-use", "اسم المستخدم مستخدم")

            rec = AuthRecord(
                uid=genId(),
                email=email,
                displayName=displayName,
                photoURL="",
                salt=salt,
                hash=hashed,
                createdAt=int(time.time() * 1000),
            )
            saveAuth(rec)
            putDoc(
                "users",
                rec.uid,
                {
                    "uid": rec.uid,
                    "email": email,
                    "displayName": displayName,
                    "photoURL": "",
                    "plan": "free",
                    "serverCount": 0,
                    "balance": defaultBalance(),
                    "role": "user",
                    "createdAt": {"__ts": int(time.time() * 1000)},
                },
            )
            return api_ok({"token": signToken(rec.uid), "user": publicUser(rec)})

        if route == "/api/auth/login":
            raw_email = str(body.get("email") or "").strip().lower()
            email = username_to_email(raw_email)
            password = str(body.get("password") or "")
            key = f"login|{req.ip}|{email}"
            if not hitAttempt(key, 8, 10 * 60 * 1000, False):
                return api_fail(429, "auth/too-many-requests", "محاولات كثيرة، حاول لاحقاً")
            rec = authByEmail.get(email)
            if not (await checkPassword(rec, password)) or rec is None:
                hitAttempt(key, 8, 10 * 60 * 1000, True)
                return api_fail(401, "auth/invalid-credential", "اسم المستخدم أو كلمة المرور غير صحيحة")
            _clear_attempt(key)
            return api_ok({"token": signToken(rec.uid), "user": publicUser(rec)})

        if route == "/api/auth/me":
            uid = uidFromHeader(req.authorization)
            rec = authByUid.get(uid) if uid else None
            return api_ok({"user": publicUser(rec)}) if rec else api_fail(401, "auth/unauthenticated", "انتهت الجلسة")

        if route == "/api/auth/profile":
            uid = uidFromHeader(req.authorization)
            rec = authByUid.get(uid) if uid else None
            if not rec:
                return api_fail(401, "auth/unauthenticated", "انتهت الجلسة")
            if isinstance(body.get("displayName"), str) and body["displayName"].strip():
                rec.displayName = body["displayName"].strip()[:50]
            if isinstance(body.get("photoURL"), str):
                rec.photoURL = body["photoURL"][:500]
            saveAuth(rec)
            prof = getDoc("users", rec.uid)
            if prof:
                putDoc("users", rec.uid, {**prof, "displayName": rec.displayName})
            return api_ok({"user": publicUser(rec)})

        if route.startswith("/api/db/"):
            ctx = ctxFor(uidFromHeader(req.authorization))
            op = route[len("/api/db/") :]

            if op == "list":
                csegs = splitPath(body.get("path"))
                if not csegs or len(csegs) % 2 == 0:
                    return api_fail(400, "invalid-argument", "مسار غير صالح")
                cp = "/".join(csegs)
                if len(csegs) == 3 and not canRead([*csegs, "x"], None, ctx):
                    return api_fail(403, "permission-denied", "غير مسموح")
                if len(csegs) > 3:
                    return api_fail(400, "invalid-argument", "مسار غير صالح")

                rows: List[Tuple[str, Doc]] = [
                    (doc_id, d) for doc_id, d in listDocs(cp) if canRead([*csegs, doc_id], d, ctx)
                ]
                wheres = body.get("where") if isinstance(body.get("where"), list) else []
                rows = [
                    (doc_id, d)
                    for doc_id, d in rows
                    if all(matchesWhere(d, w) for w in wheres if isinstance(w, dict))
                ]

                orders = body.get("orderBy") if isinstance(body.get("orderBy"), list) else []
                if orders:
                    valid_orders = [o for o in orders if isinstance(o, dict) and isinstance(o.get("field"), str)]
                    rows = [(doc_id, d) for doc_id, d in rows if all(o["field"] in d for o in valid_orders)]

                    def _cmp_rows(a_item: Tuple[str, Doc], b_item: Tuple[str, Doc]) -> int:
                        _, a_doc = a_item
                        _, b_doc = b_item
                        for o in valid_orders:
                            c = cmpVals(a_doc.get(o["field"]), b_doc.get(o["field"]))
                            if c != 0:
                                return -c if o.get("dir") == "desc" else c
                        return 0

                    rows.sort(key=cmp_to_key(_cmp_rows))
                else:
                    rows.sort(key=lambda pair: pair[0])

                lim = body.get("limit")
                if _is_number(lim) and lim > 0:
                    rows = rows[: int(lim)]

                docs_out: List[Dict[str, Any]] = []
                for doc_id, data in rows:
                    if cp == "rechargeRequests" and ctx.isAdmin:
                        summary = {k: v for k, v in data.items() if k != "screenshotDataUrl"}
                        docs_out.append({"id": doc_id, "data": summary})
                    else:
                        docs_out.append({"id": doc_id, "data": data})
                return api_ok({"docs": docs_out})

            segs = splitPath(body.get("path"))
            expected_parity = 1 if op == "add" else 0
            if not segs or (len(segs) % 2) != expected_parity or len(segs) > 4:
                return api_fail(400, "invalid-argument", "مسار غير صالح")

            if op == "get":
                cp = "/".join(segs[:-1])
                doc_id = segs[-1]
                d = getDoc(cp, doc_id)
                if not canRead(segs, d, ctx):
                    return api_fail(403, "permission-denied", "غير مسموح") if d else api_ok({"exists": False})
                return api_ok({"exists": True, "id": doc_id, "data": d}) if d else api_ok({"exists": False})

            raw_data = body.get("data")
            data: Doc = resolveSentinels(raw_data) if isinstance(raw_data, dict) else {}

            if op == "add":
                doc_id = genId()
                full = [*segs, doc_id]
                r = checkWrite("set", full, None, data, False, ctx)
                if not r.ok:
                    return api_fail(403, "permission-denied", r.msg)
                target_cp = "/".join(segs)
                putDoc(target_cp, doc_id, r.data)
                if target_cp == "rechargeRequests":
                    d = r.data
                    msg = (
                        f"NEXUS VPS | طلب دفع جديد\n"
                        f"المستخدم: {str(d.get('email') or d.get('uid') or 'غير معروف')}\n"
                        f"المبلغ: {float(d.get('amount') or 0)} {str(d.get('currency') or '')}\n"
                        f"الوسيلة: {str(d.get('methodName') or 'غير محددة')}\n"
                        f"الخطة: {str(d.get('planName') or 'شحن رصيد')}\n"
                        f"افتح لوحة المالك لمراجعة الإثبات."
                    )
                    asyncio.create_task(notifyOwner(msg))
                return api_ok({"id": doc_id})

            cp = "/".join(segs[:-1])
            doc_id = segs[-1]
            old = getDoc(cp, doc_id)

            if op in ("set", "update"):
                if (
                    cp == "rechargeRequests"
                    and ctx.isAdmin
                    and old
                    and old.get("status") != "pending"
                    and data.get("status")
                    and data.get("status") != old.get("status")
                ):
                    return api_fail(409, "payment/already-reviewed", "تمت مراجعة طلب الدفع بالفعل")
                r = checkWrite(op, segs, old, data, op == "set" and body.get("merge") is True, ctx)
                if not r.ok:
                    return api_fail(403, "permission-denied", r.msg)
                putDoc(cp, doc_id, r.data)
                if (
                    cp == "rechargeRequests"
                    and (old or {}).get("status") == "pending"
                    and r.data.get("status") in ("approved", "rejected")
                ):
                    is_approved = r.data.get("status") == "approved"
                    plan_part = f" وتفعيل خطة {r.data['planName']}" if r.data.get("planName") else " وإضافة الرصيد"
                    user_msg = (
                        f"NEXUS VPS: تمت الموافقة على طلب الدفع الخاص بك{plan_part}."
                        if is_approved
                        else "NEXUS VPS: تم رفض طلب الدفع. راجع لوحة حسابك أو تواصل مع الدعم لمعرفة التفاصيل."
                    )
                    asyncio.create_task(notifyTelegramUser(r.data.get("telegram"), user_msg))
                    owner_msg = (
                        f"NEXUS VPS | تحديث طلب دفع\n"
                        f"الحالة: {'مقبول' if is_approved else 'مرفوض'}\n"
                        f"المستخدم: {str(r.data.get('email') or r.data.get('uid') or '')}"
                    )
                    asyncio.create_task(notifyOwner(owner_msg))
                return api_ok({"id": doc_id})

            if op == "delete":
                r = checkWrite("delete", segs, old, {}, False, ctx)
                if not r.ok:
                    return api_fail(403, "permission-denied", r.msg)
                removeDoc(cp, doc_id)
                return api_ok()

        return api_fail(404, "not-found", "المسار غير موجود")
    except Exception as e:
        print(f"[api] خطأ: {e}", file=sys.stderr)
        err_msg = (
            f"NEXUS VPS | خطأ API\n"
            f"المسار: {route}\n"
            f"النوع: {type(e).__name__}\n"
            f"الرسالة: {str(e)[:700]}"
        )
        asyncio.create_task(notifyOwner(err_msg))
        return api_fail(500, "internal", "خطأ داخلي في الخادم")


def authorizeServer(authorization: Optional[str], serverId: str) -> Dict[str, Any]:
    uid = uidFromHeader(authorization)
    if not uid:
        return {"ok": False, "status": 401, "message": "يجب تسجيل الدخول"}
    ctx = ctxFor(uid)
    if ctx.banned and not ctx.isAdmin:
        return {"ok": False, "status": 403, "message": "الحساب محظور"}
    if not SEG_RE.match(serverId) or not getDoc("servers", serverId):
        return {"ok": False, "status": 404, "message": "السيرفر غير موجود"}
    if not ownsServer(ctx, serverId):
        return {"ok": False, "status": 403, "message": "غير مسموح"}
    return {"ok": True, "uid": uid}


def userFromHeader(authorization: Optional[str]) -> Optional[Dict[str, Any]]:
    uid = uidFromHeader(authorization)
    if not uid:
        return None
    ctx = ctxFor(uid)
    if ctx.banned and not ctx.isAdmin:
        return None
    rec = authByUid.get(uid)
    if not rec:
        return None
    username = rec.email.split("@")[0] if "@" in rec.email else rec.email
    return {"uid": uid, "username": username, "isAdmin": ctx.isAdmin}


# ==============================================================================
# 11. منطق الاشتراكات، خلفية الكونسول، التنبيهات، والمحرر عن بُعد (Services)
# ==============================================================================

def _extract_dt(value: Any) -> Optional[dt_datetime]:
    if value is None:
        return None
    if isinstance(value, Timestamp):
        return value.to_date()
    if isinstance(value, dt_datetime):
        return value if value.tzinfo else value.replace(tzinfo=timezone.utc)
    if isinstance(value, (int, float)):
        return dt_datetime.fromtimestamp(float(value) / 1000.0, tz=timezone.utc)
    if isinstance(value, str):
        try:
            dt = dt_datetime.fromisoformat(value)
            return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
        except ValueError:
            return None
    return None


def is_server_expired(server: ServerInstance, now: Optional[dt_datetime] = None) -> bool:
    if server.plan == Plan.UNLIMITED:
        return False
    current_now = now or dt_datetime.now(timezone.utc)
    if server.plan == Plan.PREMIUM:
        expiry = _extract_dt(server.expires_at)
        return bool(expiry and current_now > expiry)
    last_renewed = _extract_dt(server.last_renewed_at)
    if not last_renewed:
        return False
    return (current_now - last_renewed) > timedelta(days=6)


def get_grace_period_status(server: ServerInstance, now: Optional[dt_datetime] = None) -> Optional[str]:
    if not is_server_expired(server, now):
        return None
    current_now = now or dt_datetime.now(timezone.utc)
    if server.plan == Plan.PREMIUM:
        expiry = _extract_dt(server.expires_at)
        if not expiry:
            return None
        diff_days = (current_now - expiry).days
        return "stopped" if diff_days >= 0 else "grace"
    last_renewed = _extract_dt(server.last_renewed_at)
    if not last_renewed:
        return None
    expiry = last_renewed + timedelta(days=6)
    diff_days = (current_now - expiry).days
    return "stopped" if diff_days >= 0 else "grace"


def check_expired_servers(servers: List[ServerInstance], now: Optional[dt_datetime] = None) -> List[ServerInstance]:
    updated: List[ServerInstance] = []
    for srv in servers:
        if srv.plan == Plan.UNLIMITED:
            continue
        grace_status = get_grace_period_status(srv, now)
        if grace_status == "stopped" and srv.status != ServerStatus.SUSPENDED:
            srv.status = ServerStatus.SUSPENDED
            srv.is_suspended = True
            updated.append(srv)
        elif srv.plan == Plan.FREE and is_server_expired(srv, now) and srv.status != ServerStatus.STOPPED:
            srv.status = ServerStatus.SUSPENDED
            srv.is_suspended = True
            updated.append(srv)
    return updated


@dataclass
class ToastNotice:
    id: str
    message: str
    tone: str = "info"
    created_at: float = field(default_factory=time.time)


class ToastAlertService:
    def __init__(self, max_items: int = 100) -> None:
        self._lock = threading.Lock()
        self._max_items = max_items
        self._history: List[ToastNotice] = []

    def push(self, message: str, tone: str = "info") -> ToastNotice:
        clean_tone = tone if tone in {"info", "success", "error"} else "info"
        item = ToastNotice(
            id=secrets.token_hex(6),
            message=str(message),
            tone=clean_tone,
        )
        with self._lock:
            self._history.insert(0, item)
            if len(self._history) > self._max_items:
                self._history = self._history[: self._max_items]
        return item

    def list_recent(self, limit_n: int = 20) -> List[Dict[str, Any]]:
        with self._lock:
            items = self._history[: max(0, limit_n)]
        return [
            {
                "id": x.id,
                "message": x.message,
                "tone": x.tone,
                "createdAt": x.created_at,
            }
            for x in items
        ]


toast_alerts = ToastAlertService()


def app_alert(message: str, tone: str = "info") -> Dict[str, Any]:
    notice = toast_alerts.push(message=message, tone=tone)
    return {
        "id": notice.id,
        "message": notice.message,
        "tone": notice.tone,
        "createdAt": notice.created_at,
    }


class ConsoleBgService:
    def __init__(self, storage_key: str = CONSOLE_BG_KEY, default_bg: str = DEFAULT_CONSOLE_BG) -> None:
        self.storage_key = storage_key
        self.default_bg = default_bg
        self._local_cache: Dict[str, str] = {}
        self.error: str = ""

    def load_for_user(self, uid: Optional[str]) -> Dict[str, str]:
        self.error = ""
        local_val = self._local_cache.get(uid or "__guest__", "")
        image = local_val
        if uid:
            u_doc = getDoc("users", uid) or {}
            saved = u_doc.get("consoleBg")
            if isinstance(saved, str) and saved:
                image = saved
                self._local_cache[uid] = saved
        active = image or self.default_bg
        return {
            "image": image,
            "active": active,
            "error": self.error,
        }

    def persist(self, uid: Optional[str], value: str) -> Dict[str, str]:
        scope_key = uid or "__guest__"
        if value:
            self._local_cache[scope_key] = value
        else:
            self._local_cache.pop(scope_key, None)
        if uid:
            u_doc = getDoc("users", uid)
            if u_doc:
                putDoc("users", uid, {**u_doc, "consoleBg": value})
        return {
            "image": value,
            "active": value or self.default_bg,
            "error": self.error,
        }

    def pick_bytes(
        self,
        uid: Optional[str],
        filename: str,
        content_type: str,
        raw_bytes: bytes,
    ) -> Dict[str, Any]:
        if not content_type.startswith("image/"):
            self.error = "Please choose an image file."
            app_alert(self.error, "error")
            return {"ok": False, "error": self.error, **self.load_for_user(uid)}
        if not raw_bytes:
            self.error = "Could not read this image."
            app_alert(self.error, "error")
            return {"ok": False, "error": self.error, **self.load_for_user(uid)}

        self.error = ""
        encoded = base64.b64encode(raw_bytes).decode("ascii")
        mime = content_type if ";" not in content_type else content_type.split(";", 1)[0]
        data_url = f"data:{mime};base64,{encoded}"
        state = self.persist(uid, data_url)
        return {"ok": True, "filename": filename, **state}

    def clear(self, uid: Optional[str]) -> Dict[str, str]:
        self.error = ""
        return self.persist(uid, "")


console_bg_service = ConsoleBgService()


def _verify_telegram_webapp_init_data(init_data: str) -> Optional[Dict[str, Any]]:
    if not init_data or not tg_token:
        return None
    try:
        parsed = dict(urllib.parse.parse_qsl(init_data, keep_blank_values=True))
        received_hash = parsed.pop("hash", "")
        if not received_hash:
            return None
        data_check_string = "\n".join(f"{k}={v}" for k, v in sorted(parsed.items()))
        secret_key = hmac.new(b"WebAppData", tg_token.encode("utf-8"), hashlib.sha256).digest()
        calculated_hash = hmac.new(secret_key, data_check_string.encode("utf-8"), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(calculated_hash, received_hash):
            return None
        user_json = parsed.get("user")
        return json.loads(user_json) if user_json else {}
    except Exception:
        return None


def _resolve_editor_token_target(owner_id: str, file_token: str) -> Optional[Dict[str, str]]:
    """يستخرج مسار الملف واسمه من الرمز المسجل في قاعدة البيانات أو يفك التشفير الآمن."""
    doc = getDoc("editorTokens", file_token)
    if doc and str(doc.get("owner")) == str(owner_id):
        return {
            "uid": str(doc.get("uid") or owner_id),
            "path": str(doc.get("path") or "main.py"),
            "chatId": str(doc.get("chatId") or owner_id),
        }
    # دعم فك الترميز المباشر إذا كان token بصيغة base64 للمسار
    try:
        padded = file_token + "=" * ((4 - len(file_token) % 4) % 4)
        decoded = base64.urlsafe_b64decode(padded.encode("ascii")).decode("utf-8")
        if decoded and not isSuspiciousPath(decoded):
            return {"uid": owner_id, "path": decoded, "chatId": owner_id}
    except Exception:
        pass
    return None


# ==============================================================================
# 12. المجتمع والدعم الفني والدومينات والإدارة (community)
# ==============================================================================


def _clean_str(v: Any, max_len: int) -> str:
    return v.strip()[:max_len] if isinstance(v, str) else ""


def _now_ms_int() -> int:
    return int(time.time() * 1000)


DOMAIN_RE = re.compile(r"^(?=.{4,253}$)([a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z]{2,63}$")


def _resolve_txt_sync(domain: str) -> str:
    try:
        import dns.resolver  # type: ignore

        answers = dns.resolver.resolve(domain, "TXT", lifetime=5.0)
        parts: List[str] = []
        for rdata in answers:
            for s in getattr(rdata, "strings", []):
                parts.append(s.decode("utf-8", errors="replace") if isinstance(s, bytes) else str(s))
        return "".join(parts)
    except ImportError:
        pass

    def _build_query(qname: str) -> bytes:
        header = b"\x12\x34\x01\x00\x00\x01\x00\x00\x00\x00\x00\x00"
        q = b""
        for label in qname.split("."):
            b = label.encode("ascii")
            q += bytes([len(b)]) + b
        q += b"\x00\x00\x10\x00\x01"
        return header + q

    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.settimeout(4.0)
    try:
        for srv in ("1.1.1.1", "8.8.8.8"):
            try:
                sock.sendto(_build_query(domain), (srv, 53))
                pkt, _ = sock.recvfrom(4096)
                if len(pkt) > 12:
                    return pkt.decode("latin-1", errors="ignore")
            except Exception:
                continue
        raise RuntimeError("DNS TXT lookup failed")
    finally:
        sock.close()


def registerCommunityRoutes(app: FastAPI) -> None:
    def _audit(actor: str, action: str, target: str, details: str = "") -> None:
        audit_id = genId()
        putDoc(
            "auditLogs",
            audit_id,
            {
                "actor": actor,
                "action": action,
                "target": target,
                "details": details[:300],
                "at": _now_ms_int(),
            },
        )

    def _settings() -> Dict[str, Any]:
        doc = getDoc("communitySettings", "global")
        if doc:
            return doc
        return {
            "chatEnabled": True,
            "chatReadOnly": False,
            "supportEnabled": True,
            "maxMessageLength": 2000,
        }

    @app.get("/api/community/settings")
    async def get_community_settings(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        return _settings()

    @app.post("/api/community/settings")
    async def post_community_settings(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        if not u.get("isAdmin"):
            return JSONResponse(status_code=403, content={"message": "هذه العملية للمطور فقط"})
        try:
            body = await req.json()
        except Exception:
            body = {}
        if not isinstance(body, dict):
            body = {}
        old = _settings()
        nxt = {
            **old,
            "chatEnabled": body["chatEnabled"] if isinstance(body.get("chatEnabled"), bool) else old.get("chatEnabled", True),
            "chatReadOnly": body["chatReadOnly"] if isinstance(body.get("chatReadOnly"), bool) else old.get("chatReadOnly", False),
            "supportEnabled": body["supportEnabled"] if isinstance(body.get("supportEnabled"), bool) else old.get("supportEnabled", True),
        }
        putDoc("communitySettings", "global", nxt)
        _audit(u["uid"], "community.settings", "global")
        return nxt

    @app.get("/api/community/messages")
    async def get_community_messages(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        s = _settings()
        if not s.get("chatEnabled", True):
            return JSONResponse(status_code=423, content={"message": "الدردشة مغلقة من الإدارة"})
        try:
            after = max(0, int(float(req.query_params.get("after") or "0")))
        except ValueError:
            after = 0
        rows: List[Dict[str, Any]] = []
        for msg_id, d in listDocs("communityMessages"):
            if int(d.get("createdAt", 0)) > after and not d.get("deletedAt"):
                rows.append({"id": msg_id, **d})
        rows.sort(key=lambda a: int(a.get("createdAt", 0)))
        rows = rows[-100:]
        return {"messages": rows, "serverTime": _now_ms_int(), "readOnly": bool(s.get("chatReadOnly"))}

    @app.post("/api/community/messages")
    async def post_community_message(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        s = _settings()
        if not s.get("chatEnabled", True):
            return JSONResponse(status_code=423, content={"message": "الدردشة مغلقة"})
        if s.get("chatReadOnly") and not u.get("isAdmin"):
            return JSONResponse(status_code=423, content={"message": "الدردشة للقراءة فقط حالياً"})
        try:
            body = await req.json()
        except Exception:
            body = {}
        if not isinstance(body, dict):
            body = {}
        max_len = min(2000, int(s.get("maxMessageLength") or 2000))
        text = _clean_str(body.get("text"), max_len)
        if not text:
            return JSONResponse(status_code=400, content={"message": "اكتب رسالة أولاً"})
        msg_id = genId()
        profile = getDoc("users", u["uid"]) or {}
        msg = {
            "uid": u["uid"],
            "displayName": _clean_str(profile.get("displayName") or u["username"], 50),
            "text": text,
            "createdAt": _now_ms_int(),
        }
        putDoc("communityMessages", msg_id, msg)
        return JSONResponse(status_code=201, content={"id": msg_id, **msg})

    @app.delete("/api/community/messages/{msg_id}")
    async def delete_community_message(msg_id: str, req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        msg = getDoc("communityMessages", msg_id)
        if not msg:
            return JSONResponse(status_code=404, content={"message": "الرسالة غير موجودة"})
        if not u.get("isAdmin") and msg.get("uid") != u["uid"]:
            return JSONResponse(status_code=403, content={"message": "غير مسموح"})
        removeDoc("communityMessages", msg_id)
        _audit(u["uid"], "chat.message.delete", msg_id)
        return {"ok": True}

    @app.post("/api/support/tickets")
    async def create_support_ticket(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        if not _settings().get("supportEnabled", True):
            return JSONResponse(status_code=423, content={"message": "الدعم مغلق مؤقتاً"})
        try:
            body = await req.json()
        except Exception:
            body = {}
        if not isinstance(body, dict):
            body = {}
        text = _clean_str(body.get("text"), 3000)
        if not text:
            return JSONResponse(status_code=400, content={"message": "اكتب تفاصيل طلبك"})
        ticket_id = genId()
        ts = _now_ms_int()
        putDoc(
            "supportTickets",
            ticket_id,
            {
                "uid": u["uid"],
                "subject": _clean_str(body.get("subject"), 100) or "طلب دعم",
                "status": "open",
                "messages": [{"uid": u["uid"], "text": text, "at": ts}],
                "createdAt": ts,
                "updatedAt": ts,
            },
        )
        return JSONResponse(status_code=201, content={"id": ticket_id})

    @app.get("/api/support/tickets")
    async def list_support_tickets(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        rows: List[Dict[str, Any]] = []
        for tid, d in listDocs("supportTickets"):
            if u.get("isAdmin") or d.get("uid") == u["uid"]:
                rows.append({"id": tid, **d})
        rows.sort(key=lambda b: int(b.get("updatedAt", 0)), reverse=True)
        return {"tickets": rows}

    @app.post("/api/support/tickets/{ticket_id}/reply")
    async def reply_support_ticket(ticket_id: str, req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        ticket = getDoc("supportTickets", ticket_id)
        if not ticket:
            return JSONResponse(status_code=404, content={"message": "التذكرة غير موجودة"})
        if not u.get("isAdmin") and ticket.get("uid") != u["uid"]:
            return JSONResponse(status_code=403, content={"message": "غير مسموح"})
        try:
            body = await req.json()
        except Exception:
            body = {}
        if not isinstance(body, dict):
            body = {}
        text = _clean_str(body.get("text"), 3000)
        if not text:
            return JSONResponse(status_code=400, content={"message": "الرد فارغ"})
        messages = list(ticket.get("messages")) if isinstance(ticket.get("messages"), list) else []
        ts = _now_ms_int()
        messages.append({"uid": u["uid"], "text": text, "at": ts, "admin": bool(u.get("isAdmin"))})
        putDoc(
            "supportTickets",
            ticket_id,
            {
                **ticket,
                "messages": messages[-500:],
                "status": "answered" if u.get("isAdmin") else "open",
                "updatedAt": ts,
            },
        )
        return {"ok": True}

    @app.delete("/api/support/tickets/{ticket_id}/messages/{index}")
    async def delete_ticket_message(ticket_id: str, index: int, req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        if not u.get("isAdmin"):
            return JSONResponse(status_code=403, content={"message": "هذه العملية للمطور فقط"})
        ticket = getDoc("supportTickets", ticket_id)
        if not ticket:
            return JSONResponse(status_code=404, content={"message": "التذكرة غير موجودة"})
        messages = list(ticket.get("messages")) if isinstance(ticket.get("messages"), list) else []
        if index < 0 or index >= len(messages):
            return JSONResponse(status_code=404, content={"message": "الرسالة غير موجودة"})
        messages.pop(index)
        putDoc("supportTickets", ticket_id, {**ticket, "messages": messages, "updatedAt": _now_ms_int()})
        _audit(u["uid"], "support.message.delete", f"{ticket_id}:{index}")
        return {"ok": True}

    @app.delete("/api/support/tickets/{ticket_id}")
    async def delete_support_ticket(ticket_id: str, req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        ticket = getDoc("supportTickets", ticket_id)
        if not ticket:
            return JSONResponse(status_code=404, content={"message": "التذكرة غير موجودة"})
        if not u.get("isAdmin") and ticket.get("uid") != u["uid"]:
            return JSONResponse(status_code=403, content={"message": "غير مسموح"})
        removeDoc("supportTickets", ticket_id)
        _audit(u["uid"], "support.ticket.delete", ticket_id)
        return {"ok": True}

    @app.post("/api/support/tickets/{ticket_id}/status")
    async def update_ticket_status(ticket_id: str, req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        if not u.get("isAdmin"):
            return JSONResponse(status_code=403, content={"message": "هذه العملية للمطور فقط"})
        ticket = getDoc("supportTickets", ticket_id)
        if not ticket:
            return JSONResponse(status_code=404, content={"message": "التذكرة غير موجودة"})
        try:
            body = await req.json()
        except Exception:
            body = {}
        if not isinstance(body, dict):
            body = {}
        status = body.get("status") if body.get("status") in ("open", "in_progress", "answered", "closed") else None
        if not status:
            return JSONResponse(status_code=400, content={"message": "حالة غير صالحة"})
        putDoc("supportTickets", ticket_id, {**ticket, "status": status, "updatedAt": _now_ms_int()})
        _audit(u["uid"], "support.status", ticket_id, status)
        return {"ok": True}

    @app.get("/api/domains")
    async def get_domains(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        rows = [
            {"id": did, **d}
            for did, d in listDocs("domains")
            if u.get("isAdmin") or d.get("uid") == u["uid"]
        ]
        return {"domains": rows}

    @app.post("/api/domains")
    async def add_domain(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        try:
            body = await req.json()
        except Exception:
            body = {}
        if not isinstance(body, dict):
            body = {}
        domain = _clean_str(body.get("domain"), 253).lower().rstrip(".")
        project_id = _clean_str(body.get("projectId"), 100)
        if not DOMAIN_RE.match(domain):
            return JSONResponse(status_code=400, content={"message": "اسم الدومين غير صالح"})
        duplicate = any(d.get("domain") == domain for _, d in listDocs("domains"))
        if duplicate:
            return JSONResponse(status_code=409, content={"message": "الدومين مستخدم بالفعل"})
        did = genId()
        token = f"nexus-verify={genId()}"
        putDoc(
            "domains",
            did,
            {
                "uid": u["uid"],
                "domain": domain,
                "projectId": project_id,
                "verificationToken": token,
                "status": "pending_dns",
                "sslStatus": "not_configured",
                "createdAt": _now_ms_int(),
            },
        )
        return JSONResponse(
            status_code=201,
            content={
                "id": did,
                "domain": domain,
                "verificationToken": token,
                "status": "pending_dns",
                "note": "يلزم إضافة سجل DNS والتحقق ثم إعداد reverse proxy وSSL على الخادم",
            },
        )

    @app.post("/api/admin/domains/{did}/verify")
    async def admin_verify_domain(did: str, req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        if not u.get("isAdmin"):
            return JSONResponse(status_code=403, content={"message": "هذه العملية للمطور فقط"})
        d = getDoc("domains", did)
        if not d:
            return JSONResponse(status_code=404, content={"message": "الدومين غير موجود"})
        try:
            flat = await asyncio.to_thread(_resolve_txt_sync, str(d.get("domain", "")))
            if str(d.get("verificationToken", "")) not in flat:
                return JSONResponse(status_code=409, content={"message": "لم يتم العثور على رمز التحقق في سجلات TXT"})
            putDoc("domains", did, {**d, "status": "dns_verified", "verifiedAt": _now_ms_int()})
            _audit(u["uid"], "domain.verify", did)
            return {
                "ok": True,
                "status": "dns_verified",
                "note": "تم التحقق من DNS. يلزم إعداد reverse proxy وSSL لتفعيل الرابط العام.",
            }
        except Exception:
            return JSONResponse(
                status_code=422,
                content={"message": "تعذر قراءة DNS. تأكد من إضافة سجل TXT وانتظر انتشار DNS."},
            )

    @app.delete("/api/domains/{did}")
    async def delete_domain(did: str, req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        d = getDoc("domains", did)
        if not d:
            return JSONResponse(status_code=404, content={"message": "الدومين غير موجود"})
        if not u.get("isAdmin") and d.get("uid") != u["uid"]:
            return JSONResponse(status_code=403, content={"message": "غير مسموح"})
        removeDoc("domains", did)
        _audit(u["uid"], "domain.delete", did)
        return {"ok": True}

    @app.get("/api/admin/community/users")
    async def admin_community_users(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        if not u.get("isAdmin"):
            return JSONResponse(status_code=403, content={"message": "هذه العملية للمطور فقط"})
        users_list = [
            {
                "uid": uid_val,
                "email": usr.get("email"),
                "displayName": usr.get("displayName"),
                "role": usr.get("role"),
                "isBanned": bool(usr.get("isBanned")),
                "createdAt": usr.get("createdAt"),
            }
            for uid_val, usr in listDocs("users")
        ]
        return {"users": users_list}

    @app.post("/api/admin/community/users/{target_uid}/ban")
    async def admin_ban_user(target_uid: str, req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        if not u.get("isAdmin"):
            return JSONResponse(status_code=403, content={"message": "هذه العملية للمطور فقط"})
        if target_uid == u["uid"]:
            return JSONResponse(status_code=400, content={"message": "لا يمكنك حظر حسابك الحالي"})
        usr = getDoc("users", target_uid)
        if not usr:
            return JSONResponse(status_code=404, content={"message": "الحساب غير موجود"})
        try:
            body = await req.json()
        except Exception:
            body = {}
        banned_flag = body.get("banned") is not False if isinstance(body, dict) else True
        putDoc("users", target_uid, {**usr, "isBanned": banned_flag})
        _audit(u["uid"], "user.ban", target_uid)
        return {"ok": True}

    @app.delete("/api/admin/community/users/{target_uid}")
    async def admin_delete_user(target_uid: str, req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "يجب تسجيل الدخول"})
        if not u.get("isAdmin"):
            return JSONResponse(status_code=403, content={"message": "هذه العملية للمطور فقط"})
        if target_uid == u["uid"]:
            return JSONResponse(status_code=400, content={"message": "لا يمكنك حذف حسابك الحالي"})
        rec = authByUid.get(target_uid)
        if not rec:
            return JSONResponse(status_code=404, content={"message": "الحساب غير موجود"})
        authByUid.pop(target_uid, None)
        authByEmail.pop(rec.email, None)
        usr = getDoc("users", target_uid)
        if usr:
            putDoc(
                "users",
                target_uid,
                {
                    **usr,
                    "isBanned": True,
                    "deletedAt": _now_ms_int(),
                    "displayName": "Deleted user",
                    "email": "",
                },
            )
        _audit(u["uid"], "user.delete_access", target_uid, "Login revoked; financial and project records retained")
        return {"ok": True, "note": "تم تعطيل تسجيل الدخول مع الاحتفاظ بالسجلات المرتبطة للمراجعة"}


# ==============================================================================
# 13. مسارات مساحة العمل والتشغيل والأدمن والصيانة (workspace_routes)
# ==============================================================================


def _as_str(v: Any) -> Optional[str]:
    return v if isinstance(v, str) else None


def _as_paths(v: Any) -> List[str]:
    if not isinstance(v, list) or len(v) == 0 or len(v) > 200 or any(not isinstance(x, str) for x in v):
        raise WsError(400, "Invalid selection")
    return list(v)


def _ws_maintenance_loop() -> None:
    while True:
        time.sleep(6 * 3600)
        try:
            asyncio.run(purgeOldTrash())
        except Exception:
            pass


def registerWorkspaceRoutes(app: FastAPI) -> None:
    async def _guard(req: Request, fn: Callable[[Request, Dict[str, Any]], Any], require_admin: bool = False):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "Please log in again"})
        try:
            if require_admin and not u.get("isAdmin"):
                raise WsError(403, "Admins only")
            return await fn(req, u)
        except WsError as e:
            return JSONResponse(status_code=e.status, content={"message": e.message})
        except Exception as e:
            print(f"[files] {e}", file=sys.stderr)
            reportSecurityIncident("workspace_internal_error", req, "Workspace handler failed", True)
            return JSONResponse(status_code=500, content={"message": "Server error"})

    async def _json_body(req: Request) -> Dict[str, Any]:
        try:
            data = await req.json()
            return data if isinstance(data, dict) else {}
        except Exception:
            return {}

    async def _raw_bytes(req: Request) -> bytes:
        body = await req.body()
        if len(body) > ws_limits["maxUpload"] + 4096:
            raise WsError(413, f"The file is larger than the upload limit ({ws_limits['maxUpload'] // MB} MB)")
        return body

    @app.get("/api/ws/status")
    async def ws_status(req: Request):
        async def _handler(_r: Request, u: Dict[str, Any]):
            py = findPython()
            return {
                "username": u["username"],
                "isAdmin": u["isAdmin"],
                "usage": {"used": await usage(u["uid"]), "quota": quotaFor(u["uid"])},
                "python": py.label if py else None,
                "limits": {
                    "maxUpload": ws_limits["maxUpload"],
                    "maxRunning": 0 if u["isAdmin"] else limitsRun["perUser"],
                    "trashDays": ws_limits["trashDays"],
                },
                "processes": listProcesses(u["uid"]),
            }

        return await _guard(req, _handler)

    @app.post("/api/ws/analyze")
    async def ws_analyze(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            return await analyzeProject(u["uid"], body.get("path", ""))

        return await _guard(req, _handler)

    @app.get("/api/ws/list")
    async def ws_list_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            return {"entries": await ws_list_entries(u["uid"], r.query_params.get("path"))}

        return await _guard(req, _handler)

    @app.get("/api/ws/read")
    async def ws_read_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            return await ws_read_file(u["uid"], r.query_params.get("path"))

        return await _guard(req, _handler)

    @app.get("/api/ws/raw")
    async def ws_raw_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            f = await ws_raw_file(u["uid"], r.query_params.get("path"))
            inline_mime = imageMime(f["name"]) if r.query_params.get("inline") == "1" else None
            content_type = inline_mime or "application/octet-stream"
            disposition_mode = "inline" if inline_mime else "attachment"
            encoded_name = urllib.parse.quote(f["name"])
            headers = {
                "Content-Type": content_type,
                "Content-Length": str(f["size"]),
                "X-Content-Type-Options": "nosniff",
                "Content-Disposition": f"{disposition_mode}; filename*=UTF-8''{encoded_name}",
            }

            def _file_iter():
                with open(f["full"], "rb") as fp:
                    while True:
                        chunk = fp.read(65536)
                        if not chunk:
                            break
                        yield chunk

            return StreamingResponse(_file_iter(), media_type=content_type, headers=headers)

        return await _guard(req, _handler)

    @app.post("/api/ws/write")
    async def ws_write_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            await ws_write_text(u["uid"], body.get("path"), body.get("content"))
            return {"ok": True}

        return await _guard(req, _handler)

    @app.post("/api/ws/create")
    async def ws_create_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            await ws_create_file(u["uid"], body.get("path"), _as_str(body.get("content")) or "")
            return {"ok": True}

        return await _guard(req, _handler)

    @app.post("/api/ws/mkdir")
    async def ws_mkdir_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            await ws_make_dir(u["uid"], body.get("path"))
            return {"ok": True}

        return await _guard(req, _handler)

    @app.post("/api/ws/rename")
    async def ws_rename_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            stopPrefix(u["uid"], segments(body.get("from")))
            await ws_rename(u["uid"], body.get("from"), body.get("to"))
            return {"ok": True}

        return await _guard(req, _handler)

    @app.post("/api/ws/delete")
    async def ws_delete_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            n = 0
            for p in _as_paths(body.get("paths")):
                segs = segments(p)
                stopPrefix(u["uid"], segs)
                await moveToTrash(u["uid"], segs)
                n += 1
            return {"moved": n}

        return await _guard(req, _handler)

    @app.put("/api/ws/upload")
    async def ws_upload_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            data = await _raw_bytes(r)
            return await ws_upload(
                u["uid"],
                r.query_params.get("path"),
                r.query_params.get("name"),
                data,
                r.query_params.get("overwrite") == "1",
            )

        return await _guard(req, _handler)

    @app.post("/api/ws/extract")
    async def ws_extract_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            file_info = await ws_raw_file(u["uid"], body.get("path"))
            segs = segments(body.get("path"))
            zip_bytes = await asyncio.to_thread(lambda p=file_info["full"]: open(p, "rb").read())
            dest_rel = "/".join(segs[:-1])
            return await extractZip(u["uid"], dest_rel, zip_bytes, body.get("overwrite") is True)

        return await _guard(req, _handler)

    @app.put("/api/ws/extract-upload")
    async def ws_extract_upload_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            data = await _raw_bytes(r)
            return await extractZip(
                u["uid"],
                r.query_params.get("path"),
                data,
                r.query_params.get("overwrite") == "1",
            )

        return await _guard(req, _handler)

    @app.get("/api/ws/backup")
    async def ws_backup_route(req: Request):
        u = userFromHeader(req.headers.get("authorization"))
        if not u:
            return JSONResponse(status_code=401, content={"message": "Please log in again"})

        queue: asyncio.Queue[Optional[bytes]] = asyncio.Queue(maxsize=16)

        async def _push(b: bytes) -> None:
            await queue.put(b)

        async def _producer() -> None:
            try:
                await writeBackup(u["uid"], _push)
            finally:
                await queue.put(None)

        asyncio.create_task(_producer())

        async def _stream_zip():
            while True:
                item = await queue.get()
                if item is None:
                    break
                yield item

        today_str = datetime.date.today().isoformat()
        headers = {
            "Content-Type": "application/zip",
            "Content-Disposition": f'attachment; filename="{u["username"]}-files-{today_str}.zip"',
        }
        return StreamingResponse(_stream_zip(), media_type="application/zip", headers=headers)

    @app.get("/api/ws/shares")
    async def ws_list_shares_route(req: Request):
        async def _handler(_r: Request, u: Dict[str, Any]):
            return {"links": await listShares(u["uid"])}

        return await _guard(req, _handler)

    @app.post("/api/ws/shares")
    async def ws_create_share_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            created = await createShare(u["uid"], body.get("path"), body.get("expiresInHours"))
            return JSONResponse(status_code=201, content=created)

        return await _guard(req, _handler)

    @app.delete("/api/ws/shares/{token}")
    async def ws_revoke_share_route(token: str, req: Request):
        async def _handler(_r: Request, u: Dict[str, Any]):
            await revokeShare(u["uid"], token)
            return {"ok": True}

        return await _guard(req, _handler)

    @app.get("/api/ws/trash")
    async def ws_list_trash_route(req: Request):
        async def _handler(_r: Request, u: Dict[str, Any]):
            return {"items": await listTrash(u["uid"])}

        return await _guard(req, _handler)

    @app.post("/api/ws/trash/restore")
    async def ws_restore_trash_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            restored_path = await restoreTrash(u["uid"], body.get("id"))
            return {"path": restored_path}

        return await _guard(req, _handler)

    @app.post("/api/ws/trash/purge")
    async def ws_purge_trash_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            await purgeTrash(u["uid"], body.get("id"))
            return {"ok": True}

        return await _guard(req, _handler)

    @app.post("/api/ws/trash/empty")
    async def ws_empty_trash_route(req: Request):
        async def _handler(_r: Request, u: Dict[str, Any]):
            await purgeTrash(u["uid"])
            return {"ok": True}

        return await _guard(req, _handler)

    @app.post("/api/ws/run")
    async def ws_run_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            keep_alive = body.get("keepAlive") if isinstance(body.get("keepAlive"), bool) else None
            return startScript(u["uid"], body.get("path"), {"keepAlive": keep_alive})

        return await _guard(req, _handler)

    @app.post("/api/ws/stop")
    async def ws_stop_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            stopScript(u["uid"], body.get("path"))
            return {"ok": True}

        return await _guard(req, _handler)

    @app.post("/api/ws/restart")
    async def ws_restart_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            return await restartScript(u["uid"], body.get("path"))

        return await _guard(req, _handler)

    @app.post("/api/ws/keepalive")
    async def ws_keepalive_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            setKeepAlive(u["uid"], body.get("path"), body.get("value") is True)
            return {"ok": True}

        return await _guard(req, _handler)

    @app.post("/api/ws/install")
    async def ws_install_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            return installRequirements(u["uid"], body.get("path"))

        return await _guard(req, _handler)

    @app.get("/api/ws/logs")
    async def ws_logs_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            raw_from = r.query_params.get("from") or r.query_params.get("from_offset")
            if raw_from is None:
                from_val = -1.0
            else:
                try:
                    from_val = float(raw_from)
                except ValueError:
                    from_val = -1.0
            return readLog(u["uid"], r.query_params.get("path"), from_val)

        return await _guard(req, _handler)

    @app.post("/api/ws/logs/clear")
    async def ws_logs_clear_route(req: Request):
        async def _handler(r: Request, u: Dict[str, Any]):
            body = await _json_body(r)
            clearLog(u["uid"], body.get("path"))
            return {"ok": True}

        return await _guard(req, _handler)

    @app.get("/api/ws/admin/overview")
    async def ws_admin_overview_route(req: Request):
        async def _handler(_r: Request, _u: Dict[str, Any]):
            return {
                "processes": listAllActive(),
                "limits": {"perUser": limitsRun["perUser"], "total": limitsRun["total"]},
            }

        return await _guard(req, _handler, require_admin=True)

    @app.post("/api/ws/admin/stop")
    async def ws_admin_stop_route(req: Request):
        async def _handler(r: Request, _u: Dict[str, Any]):
            body = await _json_body(r)
            uid_val = _as_str(body.get("uid"))
            if not uid_val:
                raise WsError(400, "Invalid user")
            stopScript(uid_val, body.get("path"))
            return {"ok": True}

        return await _guard(req, _handler, require_admin=True)

    @app.get("/api/ws/admin/security-events")
    async def ws_admin_security_events_route(req: Request):
        async def _handler(r: Request, _u: Dict[str, Any]):
            try:
                requested = float(r.query_params.get("limit") or "100")
            except ValueError:
                requested = 100.0
            limit_val = (
                max(1, min(300, int(requested)))
                if (requested == requested and abs(requested) != float("inf"))
                else 100
            )
            sec_file = Path(DATA_DIR) / "security-events.jsonl"
            events: List[Any] = []
            try:
                content = await asyncio.to_thread(lambda p=str(sec_file): open(p, "r", encoding="utf-8").read())
                lines = [ln for ln in content.splitlines() if ln.strip()][-limit_val:]
                lines.reverse()
                for line in lines:
                    try:
                        events.append(json.loads(line))
                    except Exception:
                        continue
            except FileNotFoundError:
                pass
            if not events:
                events = security_center.list_events(limit_val)
            return {"events": events, "count": len(events), "source": "local-audit-log"}

        return await _guard(req, _handler, require_admin=True)

    try:
        asyncio.get_running_loop().create_task(purgeOldTrash())
    except RuntimeError:
        pass
    threading.Thread(target=_ws_maintenance_loop, daemon=True).start()
    restoreOnBoot()


# ==============================================================================
# 14. تطبيق FastAPI والواجهات ونقطة التشغيل الرئيسية
# ==============================================================================

PRODUCTION_MODE = (os.environ.get("NODE_ENV") or os.environ.get("APP_ENV") or "").lower() == "production"

app = FastAPI(title=BRAND_NAME, docs_url=None, redoc_url=None, openapi_url=None)
installSecurity(app, PRODUCTION_MODE)
registerCommunityRoutes(app)
registerWorkspaceRoutes(app)


@app.on_event("startup")
async def _on_startup() -> None:
    await ensure_admin_account()


@app.on_event("shutdown")
def _on_shutdown() -> None:
    runShutdownHooks()


@app.get("/api/health")
async def health_check():
    return {"status": "ok", "brand": BRAND_NAME}


@app.post("/telegram/webhook")
async def telegram_webhook(
    request: Request,
    x_telegram_bot_api_secret_token: Optional[str] = Header(default=None),
):
    expected = os.environ.get("TELEGRAM_WEBHOOK_SECRET", "")
    supplied = x_telegram_bot_api_secret_token or ""
    if expected and not hmac.compare_digest(supplied.encode("utf-8"), expected.encode("utf-8")):
        return Response(status_code=401)
    try:
        body = await request.json()
    except Exception:
        return Response(status_code=400)
    message = body.get("message") or {}
    from_user = message.get("from") or {}
    username = str(from_user.get("username") or "").lstrip("@").strip().lower()
    chat_id = (message.get("chat") or {}).get("id")
    if username and chat_id is not None:
        putDoc(
            "telegramLinks",
            username,
            {"username": username, "chatId": str(chat_id), "linkedAt": time.time()},
        )
    return Response(status_code=200)


# ---------------- واجهة محرر Telegram WebApp (/api/editor/load & save) ----------------

@app.post("/api/editor/load")
async def editor_load(request: Request):
    try:
        body = await request.json()
    except Exception:
        body = {}
    owner = str(body.get("owner") or "").strip()
    file_token = str(body.get("f") or "").strip()
    init_data = str(body.get("initData") or "").strip()

    if not owner or not file_token:
        return JSONResponse(status_code=400, content={"ok": False, "error": "بيانات الرابط غير مكتملة"})

    if tg_token and init_data:
        tg_user = _verify_telegram_webapp_init_data(init_data)
        if tg_user is None:
            return JSONResponse(status_code=401, content={"ok": False, "error": "فشل التحقق من جلسة تيليجرام"})

    target = _resolve_editor_token_target(owner, file_token)
    if not target:
        return JSONResponse(status_code=404, content={"ok": False, "error": "رابط الملف غير صالح أو منتهي"})

    try:
        file_info = await ws_read_file(target["uid"], target["path"])
        return {
            "ok": True,
            "name": file_info["name"],
            "path": file_info["path"],
            "code": file_info.get("content", ""),
            "lang": file_info.get("language") or "python",
        }
    except WsError as e:
        return JSONResponse(status_code=e.status, content={"ok": False, "error": e.message})


@app.post("/api/editor/save")
async def editor_save(request: Request):
    try:
        body = await request.json()
    except Exception:
        body = {}
    owner = str(body.get("owner") or "").strip()
    file_token = str(body.get("f") or "").strip()
    code = body.get("code")
    init_data = str(body.get("initData") or "").strip()

    if not owner or not file_token or not isinstance(code, str):
        return JSONResponse(status_code=400, content={"ok": False, "error": "بيانات الحفظ غير صالحة"})

    tg_user = None
    if tg_token and init_data:
        tg_user = _verify_telegram_webapp_init_data(init_data)
        if tg_user is None:
            return JSONResponse(status_code=401, content={"ok": False, "error": "فشل التحقق من جلسة تيليجرام"})

    target = _resolve_editor_token_target(owner, file_token)
    if not target:
        return JSONResponse(status_code=404, content={"ok": False, "error": "رابط الملف غير صالح"})

    try:
        await ws_write_text(target["uid"], target["path"], code)
    except WsError as e:
        return JSONResponse(status_code=e.status, content={"ok": False, "error": e.message})

    chat_dest = str((tg_user or {}).get("id") or target.get("chatId") or owner)
    filename = os.path.basename(target["path"]) or "script.py"
    sent_ok, err_msg = await sendTelegramDocument(
        chat_dest,
        filename,
        code.encode("utf-8"),
        caption=f"✅ تم تعديل الملف: {filename}\n({BRAND_NAME})",
    )
    if sent_ok:
        return {"ok": True}
    return {"ok": True, "warn": f"تم الحفظ في المساحة، تعذر الإرسال للشات ({err_msg})"}


# ---------------- Console BG & Alerts ----------------

@app.get("/api/console-bg")
async def get_console_bg(authorization: Optional[str] = Header(default=None)):
    uid = uidFromHeader(authorization)
    return console_bg_service.load_for_user(uid)


@app.post("/api/console-bg")
async def set_console_bg(request: Request, authorization: Optional[str] = Header(default=None)):
    uid = uidFromHeader(authorization)
    content_type = request.headers.get("content-type", "")
    raw_bytes = await request.body()
    if content_type.startswith("image/"):
        filename = request.query_params.get("name", "console-bg.jpg")
        res = console_bg_service.pick_bytes(uid, filename, content_type, raw_bytes)
        status_code = 200 if res.get("ok") else 400
        return JSONResponse(status_code=status_code, content=res)
    try:
        payload = json.loads(raw_bytes.decode("utf-8")) if raw_bytes else {}
    except Exception:
        return JSONResponse(status_code=400, content={"message": "Bad request"})
    val = str(payload.get("image", ""))
    return console_bg_service.persist(uid, val)


@app.delete("/api/console-bg")
async def clear_console_bg(authorization: Optional[str] = Header(default=None)):
    uid = uidFromHeader(authorization)
    return console_bg_service.clear(uid)


@app.post("/api/alerts")
async def create_alert(request: Request):
    try:
        payload = await request.json()
    except Exception:
        payload = {}
    return app_alert(
        message=str(payload.get("message", "")),
        tone=str(payload.get("tone", "info")),
    )


@app.get("/api/alerts")
async def list_alerts(limit: int = 20):
    return {"alerts": toast_alerts.list_recent(limit)}


# ---------------- Auth, DB, Servers, Shares ----------------

@app.api_route("/api/auth/{rest:path}", methods=["GET", "POST", "PUT", "PATCH", "DELETE"])
async def route_auth(rest: str, request: Request):
    try:
        body = await request.json()
    except Exception:
        body = {}
    api_req = ApiRequest(
        method=request.method,
        path=f"/api/auth/{rest}",
        body=body,
        authorization=request.headers.get("authorization"),
        ip=request.client.host if request.client else None,
    )
    res = await handleApi(api_req)
    return JSONResponse(status_code=res.status, content=res.body)


@app.api_route("/api/db/{rest:path}", methods=["GET", "POST", "PUT", "PATCH", "DELETE"])
async def route_db(rest: str, request: Request):
    try:
        body = await request.json()
    except Exception:
        body = {}
    api_req = ApiRequest(
        method=request.method,
        path=f"/api/db/{rest}",
        body=body,
        authorization=request.headers.get("authorization"),
        ip=request.client.host if request.client else None,
    )
    res = await handleApi(api_req)
    return JSONResponse(status_code=res.status, content=res.body)


@app.post("/api/servers/{server_id}/control")
async def route_server_control(server_id: str, request: Request):
    auth_check = authorizeServer(request.headers.get("authorization"), server_id)
    if not auth_check["ok"]:
        return JSONResponse(status_code=auth_check["status"], content={"message": auth_check["message"]})
    try:
        body = await request.json()
    except Exception:
        body = {}
    action = body.get("action") if isinstance(body, dict) else None
    if action not in ("start", "stop", "restart", "suspend"):
        return JSONResponse(status_code=400, content={"message": "إجراء غير صالح"})
    srv = getDoc("servers", server_id) or {}
    next_status = "running" if action in ("start", "restart") else ("suspended" if action == "suspend" else "stopped")
    putDoc("servers", server_id, {**srv, "status": next_status})
    return {"ok": True, "serverId": server_id, "status": next_status}


@app.post("/api/execute")
async def legacy_execute():
    return JSONResponse(
        status_code=410,
        content={"message": "تم إيقاف واجهة التشغيل القديمة لأسباب أمنية. استخدم محرك تشغيل مساحة العمل."},
    )


@app.get("/s/{token}")
async def route_share_download(token: str):
    try:
        info = await resolveShare(token)
    except Exception as e:
        status = getattr(e, "status", 404)
        msg = getattr(e, "message", str(e))
        return JSONResponse(status_code=status, content={"message": msg})

    encoded_name = urllib.parse.quote(info["name"])
    headers = {
        "Content-Type": "application/octet-stream",
        "Content-Length": str(info["size"]),
        "X-Content-Type-Options": "nosniff",
        "Content-Disposition": f"attachment; filename*=UTF-8''{encoded_name}",
    }

    def _iter_file():
        with open(info["full"], "rb") as fp:
            while True:
                chunk = fp.read(65536)
                if not chunk:
                    break
                yield chunk

    return StreamingResponse(_iter_file(), media_type="application/octet-stream", headers=headers)


# ---------------- ربط ملف الواجهة الخارجي (index.html) ----------------

def render_unified_index(tab_mode: str = "home") -> Response:
    if not os.path.exists(INDEX_HTML_PATH):
        return HTMLResponse(
            status_code=500,
            content="<h1>ملف الواجهة index.html غير موجود في مسار الخادم</h1>",
        )
    with open(INDEX_HTML_PATH, "r", encoding="utf-8", errors="ignore") as f:
        html_content = f.read()

    inject_script = f"<script>window.__INITIAL_TAB__ = {json.dumps(tab_mode)};</script>"
    if "</head>" in html_content:
        html_content = html_content.replace("</head>", inject_script + "\n</head>", 1)
    else:
        html_content = inject_script + "\n" + html_content

    return HTMLResponse(content=html_content)


@app.get("/", response_class=HTMLResponse)
@app.get("/editor", response_class=HTMLResponse)
@app.get("/auth", response_class=HTMLResponse)
@app.get("/login", response_class=HTMLResponse)
@app.get("/dashboard", response_class=HTMLResponse)
@app.get("/files", response_class=HTMLResponse)
@app.get("/community", response_class=HTMLResponse)
@app.get("/recharge", response_class=HTMLResponse)
@app.get("/admin", response_class=HTMLResponse)
async def route_ui(request: Request):
    path_clean = request.url.path.strip("/") or "home"
    return render_unified_index(tab_mode=path_clean)


# ==============================================================================
# 15. اختبارات الوحدة المدمجة (--test) ونقطة التشغيل
# ==============================================================================

class SecurityAndWorkspaceTests(unittest.TestCase):
    def test_same_origin(self) -> None:
        self.assertTrue(sameOrigin("https://nexus.example", "nexus.example"))
        self.assertFalse(sameOrigin("https://evil.example", "nexus.example"))
        self.assertTrue(sameOrigin("https://app.example", "internal:3000", "https://app.example"))

    def test_suspicious_path(self) -> None:
        self.assertTrue(isSuspiciousPath("/api/../../etc/passwd"))
        self.assertTrue(isSuspiciousPath("/.env"))
        self.assertFalse(isSuspiciousPath("/api/ws/list"))

    def test_ip_masking(self) -> None:
        self.assertEqual(maskIp("203.0.113.42"), "203.0.113.0")
        self.assertEqual(maskIp("2001:db8:abcd:12:1:2:3:4"), "2001:db8:abcd:12::")


if __name__ == "__main__":
    if "--test" in sys.argv:
        unittest.main(argv=[sys.argv[0]])
    else:
        import uvicorn

        port = int(os.environ.get("PORT") or "10000")
        host = os.environ.get("HOST") or "0.0.0.0"
        print(f"{BRAND_NAME} يعمل على http://{host}:{port}")
        uvicorn.run(app, host=host, port=port, reload=False)
