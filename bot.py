#!/usr/bin/env python3
"""
Telegram Channel Forwarder - Single-File Production Edition.

Features:
- Strict channel-by-channel lock (one channel runs until all eligible work is drained;
  releases lock immediately if remaining jobs are parked in future RETRY_PENDING).
- Live monitoring (events.NewMessage) with live-priority ordering inside active channels,
  safe high-water mark tracking via idle 60s gap-poll, and whole-channel scan guard (0..0).
- Zero disk downloads: server-side send_file / send_message only (never forward_messages,
  so posts never carry a "Forwarded from" header), with automatic fresh-fetch retries
  (up to 3 attempts) on FILE_REFERENCE_EXPIRED / MEDIA_INVALID.
- Handles MessageMediaWebPage as text+preview, reactive multi-item album CaptionTooLongError
  splitting, protected content (noforwards -> ManualReview), and exact caption cleaning.
- Durable SQLite job registry (WAL + synchronous=FULL) with crash recovery, AMBIGUOUS_SEND
  reconciliation inside the locked channel, durable bot /start state machine, and conditional
  external channel leaving (only when joined by this job).
- Zero log, status, backup, or failed_posts files written to disk; minimal stdout logs only.
"""
import argparse
import asyncio
import copy
import json
import logging
import os
import random
import re
import signal
import socket
import sqlite3
import sys
import threading
import time
from contextlib import asynccontextmanager
from dataclasses import dataclass, field
from datetime import datetime, timezone
from enum import Enum
from pathlib import Path
from typing import Any, Awaitable, Callable, Dict, Iterable, List, Optional, Tuple

log = logging.getLogger("forwarder")

LOCK_FILE = "forwarder.lock"

# Job states
QUEUED = "QUEUED"
CLAIMED = "CLAIMED"
PROCESSING = "PROCESSING"
SUCCESS = "SUCCESS"
RETRY_PENDING = "RETRY_PENDING"
FAILED_PERMANENT = "FAILED_PERMANENT"
NEEDS_MANUAL_REVIEW = "NEEDS_MANUAL_REVIEW"
SKIPPED = "SKIPPED_BY_CONFIGURATION"
AMBIGUOUS = "AMBIGUOUS_SEND"

TERMINAL = (SUCCESS, SKIPPED, FAILED_PERMANENT, NEEDS_MANUAL_REVIEW)
ACTIVE = (QUEUED, CLAIMED, PROCESSING, RETRY_PENDING, AMBIGUOUS)


# ==============================================================================
# 1. OUTCOMES & ERROR CLASSIFICATION
# ==============================================================================

class JobOutcome(Exception):
    def __init__(self, reason: str = ""):
        super().__init__(reason)
        self.reason = reason


class SkipJob(JobOutcome):
    pass


class PermanentFailure(JobOutcome):
    pass


class ManualReview(JobOutcome):
    pass


class AmbiguousSend(JobOutcome):
    pass


class RetryJob(JobOutcome):
    def __init__(self, reason: str = "", delay: Optional[float] = None):
        super().__init__(reason)
        self.delay = delay


class SourceGone(Exception):
    pass


class ChannelUnavailable(Exception):
    pass


def retry_backoff(attempts: int, base: float = 30.0, cap: float = 1800.0) -> float:
    return min(cap, base * (2 ** max(0, attempts - 1)))


class Cat(str, Enum):
    FILE_REF = "file_reference"
    FLOOD = "flood_wait"
    SLOW_MODE = "slow_mode"
    NETWORK = "network"
    TOO_LARGE = "file_too_large"
    CAPTION = "caption_too_long"
    MEDIA_INVALID = "media_invalid"
    PROTECTED = "protected_content"
    PERMISSION = "permission_denied"
    DELETED = "deleted_source"
    INVALID_DEST = "invalid_destination"
    UNKNOWN = "unknown"


_CAMEL = re.compile(r"(?<!^)(?=[A-Z])")

_RULES: List[Tuple[Cat, Tuple[str, ...]]] = [
    (Cat.PROTECTED,     ("FORWARDS_RESTRICTED", "NOFORWARDS")),
    (Cat.FLOOD,         ("FLOOD",)),
    (Cat.SLOW_MODE,     ("SLOW_MODE", "SLOWMODE")),
    (Cat.FILE_REF,      ("FILE_REFERENCE",)),
    (Cat.TOO_LARGE,     ("TOO_BIG", "FILE_PARTS_INVALID", "SIZE_INVALID", "FILE_TOO_LARGE")),
    (Cat.CAPTION,       ("CAPTION_TOO_LONG",)),
    (Cat.MEDIA_INVALID, ("MEDIA_EMPTY", "MEDIA_INVALID", "FILE_ID_INVALID", "FILE_MIGRATE",
                         "PHOTO_INVALID", "PHOTO_EXT_INVALID", "DOCUMENT_INVALID",
                         "MEDIA_NEW_INVALID", "EXTERNAL_URL")),
    (Cat.DELETED,       ("MESSAGE_ID_INVALID", "MESSAGE_NOT_FOUND", "MESSAGE_DELETED")),
    (Cat.INVALID_DEST,  ("PEER_ID_INVALID", "CHAT_ID_INVALID", "CHANNEL_INVALID",
                         "USERNAME_NOT_OCCUPIED", "USERNAME_INVALID", "TOPIC_ID_INVALID",
                         "TOPIC_DELETED")),
    (Cat.PERMISSION,    ("WRITE_FORBIDDEN", "ADMIN_REQUIRED", "BANNED", "CHANNEL_PRIVATE",
                         "SEND_", "FORBIDDEN", "USER_RESTRICTED", "USER_BLOCKED", "PRIVACY")),
    (Cat.NETWORK,       ("TIMEOUT", "INTERNAL_SERVER", "RPC_CALL_FAIL", "RPC_MCGET_FAIL",
                         "CONNECTION")),
]

_UNAVAILABLE = (
    "CHANNEL_PRIVATE", "USERNAME_NOT_OCCUPIED", "USERNAME_INVALID", "INVITE_HASH_EXPIRED",
    "INVITE_HASH_INVALID", "INVITE_REQUEST_SENT", "USER_BANNED_IN_CHANNEL", "CHANNEL_INVALID",
    "INVITE_HASH_EMPTY",
)


def error_names(exc: BaseException) -> str:
    cls = type(exc).__name__
    snake = _CAMEL.sub("_", re.sub(r"Error$", "", cls)).upper()
    msg = str(getattr(exc, "message", "") or "").upper()
    return f"{snake} {msg} {cls.upper()}"


def classify(exc: BaseException) -> Cat:
    if isinstance(exc, SourceGone):
        return Cat.DELETED
    if isinstance(exc, (ConnectionError, asyncio.TimeoutError, TimeoutError, EOFError, socket.gaierror)):
        return Cat.NETWORK
    if isinstance(exc, ValueError):
        t = str(exc).lower()
        if "cannot find any entity" in t or "could not find the input entity" in t:
            return Cat.INVALID_DEST
    names = error_names(exc)
    for cat, tokens in _RULES:
        if any(t in names for t in tokens):
            return cat
    return Cat.UNKNOWN


# ==============================================================================
# 2. CONFIGURATION & TEXT / LINK HELPERS
# ==============================================================================

SPEED_PROFILES: Dict[str, Dict[str, float]] = {
    "safe":   {"min_interval": 2.0, "concurrency": 1},
    "normal": {"min_interval": 1.0, "concurrency": 3},
    "fast":   {"min_interval": 0.4, "concurrency": 4},
}

DEFAULT_CONFIG: Dict[str, Any] = {
    "speed_profile": "normal",
    "sleep_times": {
        "between_channels": 5,
        "between_messages": 3,
        "between_bot_commands": 5,
        "between_bot_channel_messages": 3,
        "bot_file_wait_timeout": 25,
        "bot_check_interval": 2,
        "delete_sent_message_after": 5,
        "join_wait": 3,
        "after_leave_cooldown": 150,
    },
    "batch_processing": {
        "enabled": True,
        "batch_size": 50,
        "gap_scan_on_start": True,
    },
    "media": {
        "respect_noforwards": True,
        "verify_destination_deep": False,
    },
    "bot": {
        "page_limit": 200,
        "album_settle_seconds": 2,
        "late_wait_timeout": 120,
        "max_empty_rounds": 3,
        "allow_resend_after_timeout": False,
    },
    "jobs": {
        "lease_seconds": 900,
        "max_attempts": 8,
        "timeout_seconds": 21600,
        "inline_flood_max_seconds": 900,
        "max_flood_retries": 6,
        "album_settle_seconds": 4,
        "relay_inline_rounds": 6,
    },
    "paths": {
        "jobs_db": "forwarder_jobs.db",
        "session_dir": "sessions",
    },
}

CHANNEL_DEFAULTS: Dict[str, Any] = {
    "enabled": True,
    "monitor_new": True,
    "no_captions": False,
    "use_forum_topics": False,
    "of_mode": False,
    "direct_forward": False,
    "allowed_bots": [],
    "start_message_id": 0,
    "end_message_id": 0,
}


def deep_merge(base: Dict, over: Dict) -> Dict:
    out = copy.deepcopy(base)
    for k, v in (over or {}).items():
        if isinstance(v, dict) and isinstance(out.get(k), dict):
            out[k] = deep_merge(out[k], v)
        else:
            out[k] = v
    return out


def normalize_peer_id(cid: int) -> int:
    try:
        from telethon import utils
        return utils.get_peer_id(cid)
    except Exception:
        return cid


def validate_config(cfg: Dict) -> List[str]:
    errs = []
    chans = cfg.get("channels")
    if not isinstance(chans, list) or not chans:
        errs.append("'channels' must be a non-empty list")
        return errs
    seen = set()
    for i, ch in enumerate(chans):
        for k in ("source_channel", "destination_channel"):
            if not isinstance(ch.get(k), int):
                errs.append(f"channels[{i}].{k} must be an integer")
        src = normalize_peer_id(ch.get("source_channel", 0))
        dst = normalize_peer_id(ch.get("destination_channel", 0))
        if src == dst:
            errs.append(f"channels[{i}] source and destination are identical")
        if src in seen:
            errs.append(f"channels[{i}] duplicate source_channel {src}")
        seen.add(src)
    if cfg.get("speed_profile", "normal") not in SPEED_PROFILES:
        errs.append(f"speed_profile must be one of {list(SPEED_PROFILES)}")
    bs = cfg.get("batch_processing", {}).get("batch_size", 50)
    if not isinstance(bs, int) or bs < 1:
        errs.append("batch_processing.batch_size must be a positive integer")
    return errs


def load_config(path: str) -> Optional[Dict]:
    p = Path(path)
    if not p.exists():
        log.error("Config not found: %s", path)
        return None
    try:
        raw = json.loads(p.read_text(encoding="utf-8"))
    except Exception as e:
        log.error("Config parse error: %s", e)
        return None
    cfg = deep_merge(DEFAULT_CONFIG, {k: v for k, v in raw.items() if k != "channels"})
    channels = []
    for c in raw.get("channels", []):
        merged = deep_merge(CHANNEL_DEFAULTS, c)
        if isinstance(merged.get("source_channel"), int):
            merged["source_channel"] = normalize_peer_id(merged["source_channel"])
        if isinstance(merged.get("destination_channel"), int):
            merged["destination_channel"] = normalize_peer_id(merged["destination_channel"])
        channels.append(merged)
    cfg["channels"] = channels
    errs = validate_config(cfg)
    if errs:
        for e in errs:
            log.error("Config error: %s", e)
        return None
    return cfg


TEXT_TO_REMOVE = [
    '`', '*', '@Hanime_universe', '@Hanime_Universe',
    'â†’ For Manga: @Manga_Universe', 'â†’ For Adult Manga: @Pornhwa_Haven',
    'hanime', 'Join:', 'Join :', 'Universe', 'manga-',
    '@Manga_Universe', '@Pornhwa_Haven', 'Manga', '@_', 'For :' , 'For Adult:' , 'For:' ,'For Adult :' , '→' ,
]
_REMOVE_PATTERNS = [re.compile(re.escape(t), re.IGNORECASE) for t in TEXT_TO_REMOVE]

TG_LINK_PAT = re.compile(r'(?:https?://)?t\.me/', re.IGNORECASE)
TG_PRIVATE_PAT = re.compile(r'(?:https?://)?t\.me/(?:\+|joinchat/)([a-zA-Z0-9_-]+)')
TG_PUBLIC_PAT = re.compile(r'(?:https?://)?t\.me/([a-zA-Z0-9_]{5,})')

_EMOJI_CLASS = (
    r'\U0001F300-\U0001FFFF\U00002600-\U000027BF\U0000FE00-\U0000FEFF'
    r'\U0001F900-\U0001F9FF\U00002300-\U000023FFâ¤â™¥ðŸ”¥ðŸ’‹ðŸ‘‘ðŸ’Žâœ¨ðŸŒ¸ðŸ’•ðŸ’—ðŸ’“ðŸ’žðŸ’˜\s'
)


def clean_caption(text: str) -> str:
    if not text:
        return ""
    cleaned = text
    for pat in _REMOVE_PATTERNS:
        cleaned = pat.sub('', cleaned)
    lines = [' '.join(line.split()) for line in cleaned.split('\n')]
    cleaned = '\n'.join(lines).strip()
    return re.sub(r'\n{3,}', '\n\n', cleaned)


def msg_text(message) -> str:
    return getattr(message, 'text', '') or getattr(message, 'caption', '') or ''


def is_webpage_media(media) -> bool:
    if media is None:
        return False
    try:
        from telethon.tl.types import MessageMediaWebPage
        if isinstance(media, MessageMediaWebPage):
            return True
    except Exception:
        pass
    return type(media).__name__ == "MessageMediaWebPage"


def has_sendable_media(message) -> bool:
    media = getattr(message, "media", None)
    return bool(media) and not is_webpage_media(media)


def extract_channel_link(message) -> Optional[Tuple[str, str]]:
    text = msg_text(message)
    m = re.search(r't\.me/(?:\+|joinchat/)([a-zA-Z0-9_-]+)', text)
    if m:
        return ("private", m.group(1))
    m = re.search(r't\.me/([a-zA-Z0-9_]{5,})', text)
    if m and 'bot' not in m.group(1).lower():
        return ("public", f"@{m.group(1)}")
    return None


def extract_of_post_info(message) -> Optional[Tuple[str, str, str]]:
    if not has_sendable_media(message):
        return None
    text = msg_text(message).strip()
    if not text:
        return None
    priv = TG_PRIVATE_PAT.search(text)
    pub = TG_PUBLIC_PAT.search(text)
    if priv:
        link_type, link_value = "private", priv.group(1)
    elif pub:
        if 'bot' in pub.group(1).lower():
            return None
        link_type, link_value = "public", f"@{pub.group(1)}"
    else:
        return None
    first_line = ""
    for line in text.split('\n'):
        s = line.strip()
        if s and not TG_LINK_PAT.search(s):
            first_line = s
            break
    if not first_line:
        return None
    name = re.sub(f'^[{_EMOJI_CLASS}]+', '', first_line)
    name = re.sub(f'[{_EMOJI_CLASS}]+$', '', name)
    name = re.sub(r'[^a-zA-Z0-9 ]', '', name).strip()
    name = re.sub(r' {2,}', ' ', name)
    if not name:
        name = re.sub(r'[^a-zA-Z0-9 ]', '', first_line).strip()
        name = re.sub(r' {2,}', ' ', name)
    if not name:
        return None
    return (name, link_type, link_value)


def extract_bot_links(message, allowed_bots: List[str]) -> List[Tuple[str, str]]:
    from telethon.tl.types import MessageEntityTextUrl
    urls: List[str] = []
    raw = msg_text(message)
    if raw:
        urls.extend(re.findall(r'https?://[^\s\)\"\'\]>]+', raw))
    for ent in (getattr(message, "entities", None) or []):
        if isinstance(ent, MessageEntityTextUrl) and ent.url:
            urls.append(ent.url)
    rm = getattr(message, "reply_markup", None)
    if rm is not None and hasattr(rm, 'rows'):
        for row in rm.rows:
            for b in getattr(row, 'buttons', []) or []:
                if getattr(b, 'url', None):
                    urls.append(b.url)
    seen, uniq = set(), []
    for u in urls:
        if u not in seen:
            seen.add(u)
            uniq.append(u)
    links = []
    for url in uniq:
        m = re.search(r'(?:t\.me|telegram\.me)/([^/?&#\s]+)\?start=([^&\s#]+)', url, re.IGNORECASE)
        if not m:
            continue
        bot, param = m.group(1).strip(), m.group(2).strip()
        norm = bot.lower().replace('@', '').replace('_', '')
        for allowed in allowed_bots:
            if norm == allowed.lower().replace('@', '').replace('_', ''):
                links.append((bot if bot.startswith('@') else '@' + bot, param))
                break
    return links


def get_longest_parameter(links: List[Tuple[str, str]]) -> Optional[Tuple[str, str]]:
    return max(links, key=lambda x: len(x[1])) if links else None


def should_forward(message) -> bool:
    if getattr(message, "action", None) or getattr(message, "sticker", None) or getattr(message, "poll", None):
        return False
    return bool(msg_text(message) or has_sendable_media(message))


# ==============================================================================
# 3. API COORDINATOR (GLOBAL RATE-LIMITING & FLOOD CONTROL)
# ==============================================================================

class ApiCoordinator:
    def __init__(self, profile: str = "normal", inline_flood_max: int = 900,
                 max_flood_retries: int = 6, max_net_retries: int = 4):
        self.inline_flood_max = inline_flood_max
        self.max_flood_retries = max_flood_retries
        self.max_net_retries = max_net_retries
        self._gate_lock: Optional[asyncio.Lock] = None
        self._sem: Optional[asyncio.Semaphore] = None
        self._next_slot = 0.0
        self.flood_until = 0.0
        self.profile_name = profile
        self.min_interval = 1.0
        self._conc = 3
        self.counters: Dict[str, float] = {
            "calls": 0, "flood_waits": 0, "flood_seconds": 0,
            "slow_mode_waits": 0, "network_retries": 0, "ambiguous": 0,
        }
        self.set_profile(profile)

    def set_profile(self, name: str):
        p = SPEED_PROFILES.get(name)
        if not p:
            log.warning("Unknown speed profile %r, keeping %r", name, self.profile_name)
            return
        self.profile_name = name
        self.min_interval = p["min_interval"]
        self._conc = int(p["concurrency"])
        self._sem = None

    def _ensure(self):
        if self._gate_lock is None:
            self._gate_lock = asyncio.Lock()
        if self._sem is None:
            self._sem = asyncio.Semaphore(self._conc)

    async def _gate(self):
        self._ensure()
        async with self._gate_lock:
            loop = asyncio.get_running_loop()
            now = loop.time()
            wait = max(self.flood_until - now, self._next_slot - now, 0.0)
            if wait > 0:
                await asyncio.sleep(wait)
            self._next_slot = loop.time() + self.min_interval

    async def call(self, factory: Callable[[], Awaitable], *, op: str = "api",
                   idempotent: bool = True):
        flood_n = net_n = 0
        while True:
            await self._gate()
            try:
                async with self._sem:
                    self.counters["calls"] += 1
                    return await factory()
            except asyncio.CancelledError:
                raise
            except Exception as e:
                cat = classify(e)
                if cat in (Cat.FLOOD, Cat.SLOW_MODE):
                    secs = int(getattr(e, "seconds", 0) or 30) + 1
                    key = "flood_waits" if cat is Cat.FLOOD else "slow_mode_waits"
                    self.counters[key] += 1
                    self.counters["flood_seconds"] += secs
                    if cat is Cat.FLOOD:
                        self.flood_until = max(self.flood_until, asyncio.get_running_loop().time() + secs)
                    flood_n += 1
                    log.warning("%s on %s: waiting %ss (%d/%d)", type(e).__name__, op, secs,
                                flood_n, self.max_flood_retries)
                    if secs > self.inline_flood_max or flood_n > self.max_flood_retries:
                        raise RetryJob(f"{type(e).__name__} {secs}s on {op}", delay=secs) from e
                    if cat is Cat.SLOW_MODE:
                        await asyncio.sleep(secs)
                    continue
                if cat is Cat.NETWORK:
                    if not idempotent:
                        self.counters["ambiguous"] += 1
                        raise AmbiguousSend(f"{op}: {type(e).__name__}: {e}") from e
                    net_n += 1
                    self.counters["network_retries"] += 1
                    if net_n > self.max_net_retries:
                        raise RetryJob(f"network failure on {op}: {type(e).__name__}: {e}", delay=60) from e
                    delay = min(5 * (2 ** net_n), 120)
                    log.warning("Network error on %s (%s); retry %d in %ss", op, type(e).__name__, net_n, delay)
                    await asyncio.sleep(delay)
                    continue
                raise


# ==============================================================================
# 4. DURABLE JOB STORE (SQLITE WAL, NO EVENTS TABLE)
# ==============================================================================

SCHEMA = """
CREATE TABLE IF NOT EXISTS jobs(
  job_id INTEGER PRIMARY KEY AUTOINCREMENT,
  source_channel INTEGER NOT NULL,
  source_message_id INTEGER NOT NULL,
  operation TEXT NOT NULL DEFAULT 'process',
  origin TEXT NOT NULL,                 -- live | historical | relay
  mode TEXT,
  status TEXT NOT NULL,
  attempts INTEGER NOT NULL DEFAULT 0,
  max_attempts INTEGER NOT NULL DEFAULT 8,
  next_attempt_at REAL NOT NULL DEFAULT 0,
  lease_expires_at REAL,
  worker TEXT,
  last_error TEXT,
  last_method TEXT,
  duration_s REAL,
  detail TEXT,
  created_at REAL NOT NULL,
  updated_at REAL NOT NULL,
  UNIQUE(source_channel, source_message_id, operation)
);
CREATE INDEX IF NOT EXISTS ix_jobs_sched ON jobs(source_channel, status, next_attempt_at, source_message_id);
CREATE INDEX IF NOT EXISTS ix_jobs_status ON jobs(status);

CREATE TABLE IF NOT EXISTS albums(
  source_channel INTEGER NOT NULL,
  grouped_id INTEGER NOT NULL,
  operation TEXT NOT NULL,
  job_id INTEGER NOT NULL,
  PRIMARY KEY(source_channel, grouped_id, operation)
);

CREATE TABLE IF NOT EXISTS deliveries(
  source_channel INTEGER NOT NULL,
  source_message_id INTEGER NOT NULL,
  destination_channel INTEGER NOT NULL,
  destination_message_id INTEGER,
  delivery_status TEXT NOT NULL,
  processing_mode TEXT,
  job_id INTEGER,
  created_at REAL NOT NULL
);
CREATE INDEX IF NOT EXISTS ix_deliv ON deliveries(source_channel, source_message_id, destination_channel);

CREATE TABLE IF NOT EXISTS checkpoints(
  source_channel INTEGER PRIMARY KEY,
  range_start INTEGER,
  range_end INTEGER,
  last_scanned_id INTEGER NOT NULL DEFAULT 0,
  scan_finished INTEGER NOT NULL DEFAULT 0,
  last_completed_id INTEGER NOT NULL DEFAULT 0,
  live_high_water INTEGER NOT NULL DEFAULT 0,
  updated_at REAL
);

CREATE TABLE IF NOT EXISTS bot_ops(
  op_id INTEGER PRIMARY KEY AUTOINCREMENT,
  job_id INTEGER NOT NULL UNIQUE,
  bot_username TEXT,
  start_param TEXT,
  command_msg_id INTEGER,
  command_sent_at REAL,
  last_observed_id INTEGER NOT NULL DEFAULT 0,
  last_processed_id INTEGER NOT NULL DEFAULT 0,
  files_received INTEGER NOT NULL DEFAULT 0,
  files_delivered INTEGER NOT NULL DEFAULT 0,
  empty_rounds INTEGER NOT NULL DEFAULT 0,
  state TEXT NOT NULL DEFAULT 'NEW'
);

CREATE TABLE IF NOT EXISTS meta(
  key TEXT PRIMARY KEY,
  value TEXT
);
"""


class JobStore:
    def __init__(self, path: str = "forwarder_jobs.db", lease_seconds: int = 900,
                 max_attempts: int = 8):
        self.path = path
        self.lease = lease_seconds
        self.max_attempts = max_attempts
        self._lock = threading.RLock()
        self.db = sqlite3.connect(path, check_same_thread=False, isolation_level=None)
        self.db.row_factory = sqlite3.Row
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.execute("PRAGMA synchronous=FULL")
        self.db.executescript(SCHEMA)

    def close(self):
        with self._lock:
            self.db.close()

    def get(self, job_id: int) -> Optional[Dict]:
        r = self.db.execute("SELECT * FROM jobs WHERE job_id=?", (job_id,)).fetchone()
        return dict(r) if r else None

    def enqueue(self, source: int, msg_id: int, origin: str, mode: str = None,
                operation: str = "process", grouped_id: int = None,
                not_before: float = 0.0, detail: Dict = None) -> Optional[int]:
        now = time.time()
        with self._lock:
            self.db.execute("BEGIN IMMEDIATE")
            try:
                if grouped_id:
                    a = self.db.execute(
                        "SELECT job_id FROM albums WHERE source_channel=? AND grouped_id=? AND operation=?",
                        (source, grouped_id, operation),
                    ).fetchone()
                    if a:
                        owner = self.db.execute(
                            "SELECT status, detail FROM jobs WHERE job_id=?", (a["job_id"],)
                        ).fetchone()
                        known = json.loads(owner["detail"] or "{}").get("album_ids", []) if owner else []
                        if owner and (owner["status"] in (QUEUED, RETRY_PENDING, CLAIMED, PROCESSING)
                                      or msg_id in known):
                            self.db.execute("COMMIT")
                            return None
                        grouped_id = None
                cur = self.db.execute(
                    "INSERT OR IGNORE INTO jobs(source_channel, source_message_id, operation, origin, mode, "
                    "status, max_attempts, next_attempt_at, detail, created_at, updated_at) "
                    "VALUES(?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                    (source, msg_id, operation, origin, mode, QUEUED, self.max_attempts, not_before,
                     json.dumps(detail) if detail else None, now, now),
                )
                jid = cur.lastrowid if cur.rowcount else None
                if jid and grouped_id:
                    self.db.execute(
                        "INSERT OR IGNORE INTO albums VALUES(?, ?, ?, ?)",
                        (source, grouped_id, operation, jid),
                    )
                self.db.execute("COMMIT")
            except Exception:
                self.db.execute("ROLLBACK")
                raise
        return jid

    def recover_abandoned(self, force: bool = False) -> int:
        now = time.time()
        with self._lock:
            cur = self.db.execute(
                "UPDATE jobs SET status=CASE WHEN status=? AND detail LIKE '%\"send_started\": true%' "
                "THEN ? ELSE ? END, worker=NULL, lease_expires_at=NULL, updated_at=? "
                "WHERE status IN (?, ?) AND (? OR lease_expires_at IS NULL OR lease_expires_at<?)",
                (PROCESSING, AMBIGUOUS, QUEUED, now, CLAIMED, PROCESSING, int(force), now),
            )
            return cur.rowcount

    def claim_next(self, source: int, worker: str, origin: str = None,
                   operation: str = None) -> Optional[Dict]:
        """Claim next eligible job for source. Live messages run before historical backlog."""
        now = time.time()
        q = (
            "SELECT job_id FROM jobs WHERE source_channel=? AND status IN (?, ?) "
            "AND next_attempt_at<=? "
        )
        args: List = [source, QUEUED, RETRY_PENDING, now]
        if origin:
            q += "AND origin=? "
            args.append(origin)
        else:
            q += "AND origin!='relay' "
        if operation:
            q += "AND operation=? "
            args.append(operation)
        q += "ORDER BY CASE WHEN origin='live' THEN 0 ELSE 1 END, source_message_id ASC LIMIT 1"
        with self._lock:
            self.db.execute("BEGIN IMMEDIATE")
            try:
                r = self.db.execute(q, args).fetchone()
                if not r:
                    self.db.execute("COMMIT")
                    return None
                self.db.execute(
                    "UPDATE jobs SET status=?, worker=?, lease_expires_at=?, "
                    "attempts=attempts+1, updated_at=? WHERE job_id=?",
                    (CLAIMED, worker, now + self.lease, now, r["job_id"]),
                )
                self.db.execute("COMMIT")
            except Exception:
                self.db.execute("ROLLBACK")
                raise
        return self.get(r["job_id"])

    def has_eligible_work(self, source: int) -> bool:
        now = time.time()
        r = self.db.execute(
            "SELECT 1 FROM jobs WHERE source_channel=? AND origin!='relay' "
            "AND status IN (?, ?) AND next_attempt_at<=? LIMIT 1",
            (source, QUEUED, RETRY_PENDING, now),
        ).fetchone()
        return r is not None

    def mark_processing(self, job_id: int):
        self._set(job_id, PROCESSING)

    def heartbeat(self, job_id: int):
        with self._lock:
            self.db.execute(
                "UPDATE jobs SET lease_expires_at=?, updated_at=? WHERE job_id=?",
                (time.time() + self.lease, time.time(), job_id),
            )

    def update_detail(self, job_id: int, **kv):
        with self._lock:
            j = self.get(job_id)
            if not j:
                return
            d = json.loads(j["detail"] or "{}")
            d.update(kv)
            self.db.execute(
                "UPDATE jobs SET detail=?, updated_at=? WHERE job_id=?",
                (json.dumps(d), time.time(), job_id),
            )

    def detail(self, job_id: int) -> Dict:
        j = self.get(job_id)
        return json.loads(j["detail"] or "{}") if j else {}

    def _set(self, job_id: int, status: str, error: str = None, method: str = None,
             retry_in: float = 0.0, duration: float = None):
        now = time.time()
        live = status in (CLAIMED, PROCESSING)
        with self._lock:
            self.db.execute(
                "UPDATE jobs SET status=?, last_error=COALESCE(?, last_error), "
                "last_method=COALESCE(?, last_method), next_attempt_at=?, "
                "duration_s=COALESCE(?, duration_s), "
                "worker=CASE WHEN ? THEN worker ELSE NULL END, "
                "lease_expires_at=CASE WHEN ? THEN lease_expires_at ELSE NULL END, "
                "updated_at=? WHERE job_id=?",
                (status, error, method, now + retry_in, duration, int(live), int(live), now, job_id),
            )

    def record_delivery(self, source: int, msg_id: int, dest: int, dest_ids: Iterable[Optional[int]],
                        mode: str = None, job_id: int = None, status: str = "delivered"):
        with self._lock:
            for d in (list(dest_ids) or [None]):
                self.db.execute(
                    "INSERT INTO deliveries VALUES(?, ?, ?, ?, ?, ?, ?, ?)",
                    (source, msg_id, dest, d, status, mode, job_id, time.time()),
                )

    def delivered(self, source: int, msg_id: int, dest: int) -> bool:
        return self.db.execute(
            "SELECT 1 FROM deliveries WHERE source_channel=? AND source_message_id=? "
            "AND destination_channel=? AND delivery_status='delivered' LIMIT 1",
            (source, msg_id, dest),
        ).fetchone() is not None

    def complete(self, job_id: int, method: str, dest_channel: int = None,
                 dest_ids: List[int] = None, mode: str = None,
                 source_ids: List[int] = None, duration: float = None):
        j = self.get(job_id)
        if dest_channel is not None:
            for sid in (source_ids or [j["source_message_id"]]):
                self.record_delivery(
                    j["source_channel"], sid, dest_channel, dest_ids or [None], mode or j["mode"], job_id
                )
        self._set(job_id, SUCCESS, method=method, duration=duration)
        self.advance_checkpoint(j["source_channel"])

    def skip(self, job_id: int, reason: str, duration: float = None):
        self._set(job_id, SKIPPED, error=reason, duration=duration)
        self.advance_checkpoint(self.get(job_id)["source_channel"])

    def fail_permanent(self, job_id: int, reason: str, duration: float = None):
        self._set(job_id, FAILED_PERMANENT, error=reason, duration=duration)
        self.advance_checkpoint(self.get(job_id)["source_channel"])

    def needs_manual(self, job_id: int, reason: str, duration: float = None):
        self._set(job_id, NEEDS_MANUAL_REVIEW, error=reason, duration=duration)
        self.advance_checkpoint(self.get(job_id)["source_channel"])

    def mark_ambiguous(self, job_id: int, reason: str):
        self._set(job_id, AMBIGUOUS, error=reason)

    def requeue(self, job_id: int, reason: str = "requeued"):
        with self._lock:
            self.db.execute("UPDATE jobs SET attempts=0 WHERE job_id=?", (job_id,))
        self._set(job_id, QUEUED, error=reason)

    def retry_later(self, job_id: int, reason: str, delay: float):
        j = self.get(job_id)
        if j["attempts"] >= j["max_attempts"]:
            self.needs_manual(job_id, f"max attempts ({j['max_attempts']}) reached: {reason}")
        else:
            self._set(job_id, RETRY_PENDING, error=reason, retry_in=delay)

    def requeue_all(self, statuses: Iterable[str]) -> int:
        st = list(statuses)
        with self._lock:
            cur = self.db.execute(
                f"UPDATE jobs SET status=?, attempts=0, next_attempt_at=0, updated_at=? "
                f"WHERE status IN ({','.join('?' * len(st))})",
                (QUEUED, time.time(), *st),
            )
            return cur.rowcount

    # Checkpoints
    def init_range(self, source: int, start: int, end: int):
        whole_guard = (start == 0 and end == 0)
        with self._lock:
            r = self.db.execute(
                "SELECT range_start, range_end FROM checkpoints WHERE source_channel=?", (source,)
            ).fetchone()
            if not r:
                self.db.execute(
                    "INSERT INTO checkpoints(source_channel, range_start, range_end, scan_finished, updated_at) "
                    "VALUES(?, ?, ?, ?, ?)",
                    (source, start, end, int(whole_guard), time.time()),
                )
            elif (r["range_start"], r["range_end"]) != (start, end):
                self.db.execute(
                    "UPDATE checkpoints SET range_start=?, range_end=?, last_scanned_id=0, "
                    "scan_finished=?, updated_at=? WHERE source_channel=?",
                    (start, end, int(whole_guard), time.time(), source),
                )

    def checkpoint(self, source: int) -> Dict:
        r = self.db.execute("SELECT * FROM checkpoints WHERE source_channel=?", (source,)).fetchone()
        return dict(r) if r else {}

    def set_scanned(self, source: int, last_scanned_id: int, finished: bool = False):
        with self._lock:
            self.db.execute(
                "UPDATE checkpoints SET last_scanned_id=MAX(last_scanned_id, ?), "
                "scan_finished=CASE WHEN ? THEN 1 ELSE scan_finished END, updated_at=? "
                "WHERE source_channel=?",
                (last_scanned_id, int(finished), time.time(), source),
            )

    def set_live_high_water(self, source: int, msg_id: int):
        with self._lock:
            self.db.execute(
                "INSERT INTO checkpoints(source_channel, live_high_water, updated_at) VALUES(?, ?, ?) "
                "ON CONFLICT(source_channel) DO UPDATE SET "
                "live_high_water=MAX(live_high_water, excluded.live_high_water), updated_at=excluded.updated_at",
                (source, msg_id, time.time()),
            )

    def advance_checkpoint(self, source: int):
        with self._lock:
            ph = ",".join("?" * len(TERMINAL))
            blocker = self.db.execute(
                f"SELECT MIN(source_message_id) m FROM jobs WHERE source_channel=? AND origin='historical' "
                f"AND status NOT IN ({ph})",
                (source, *TERMINAL),
            ).fetchone()["m"]
            top = self.db.execute(
                f"SELECT MAX(source_message_id) m FROM jobs WHERE source_channel=? AND origin='historical' "
                f"AND source_message_id<COALESCE(?, 1e18) AND status IN ({ph})",
                (source, blocker, *TERMINAL),
            ).fetchone()["m"]
            if top:
                self.db.execute(
                    "UPDATE checkpoints SET last_completed_id=MAX(last_completed_id, ?), updated_at=? "
                    "WHERE source_channel=?",
                    (top, time.time(), source),
                )

    # Bot ops
    def bot_op(self, job_id: int, bot: str = None, param: str = None) -> Dict:
        with self._lock:
            self.db.execute(
                "INSERT OR IGNORE INTO bot_ops(job_id, bot_username, start_param) VALUES(?, ?, ?)",
                (job_id, bot, param),
            )
            return dict(self.db.execute("SELECT * FROM bot_ops WHERE job_id=?", (job_id,)).fetchone())

    def bot_op_update(self, job_id: int, **kv):
        cols = ",".join(f"{k}=?" for k in kv)
        with self._lock:
            self.db.execute(f"UPDATE bot_ops SET {cols} WHERE job_id=?", (*kv.values(), job_id))

    def bot_op_incr(self, job_id: int, column: str, n: int = 1):
        assert column in ("files_received", "files_delivered", "empty_rounds")
        with self._lock:
            self.db.execute(f"UPDATE bot_ops SET {column}={column}+? WHERE job_id=?", (n, job_id))

    def param_done(self, source: int, bot: str, param: str, exclude_job: int) -> bool:
        r = self.db.execute(
            "SELECT 1 FROM jobs j JOIN bot_ops b ON b.job_id=j.job_id WHERE j.source_channel=? "
            "AND b.bot_username=? AND b.start_param=? AND j.status=? AND j.job_id!=? LIMIT 1",
            (source, bot, param, SUCCESS, exclude_job),
        ).fetchone()
        return r is not None

    def param_pending_before(self, source: int, bot: str, param: str, job_id: int) -> Optional[int]:
        ph = ",".join("?" * len(ACTIVE))
        r = self.db.execute(
            f"SELECT j.job_id FROM jobs j JOIN bot_ops b ON b.job_id=j.job_id WHERE j.source_channel=? "
            f"AND b.bot_username=? AND b.start_param=? AND j.status IN ({ph}) AND j.job_id<? LIMIT 1",
            (source, bot, param, *ACTIVE, job_id),
        ).fetchone()
        return r["job_id"] if r else None

    # Queries & CLI helpers
    def count_status(self, source: int, statuses: Iterable[str], operation: str = None) -> int:
        st = list(statuses)
        q = f"SELECT COUNT(*) c FROM jobs WHERE source_channel=? AND status IN ({','.join('?' * len(st))})"
        a: List = [source, *st]
        if operation:
            q += " AND operation=?"
            a.append(operation)
        return self.db.execute(q, a).fetchone()["c"]

    def active_count(self, source: int, origin: str = None, operation: str = None) -> int:
        ph = ",".join("?" * len(ACTIVE))
        q = f"SELECT COUNT(*) c FROM jobs WHERE source_channel=? AND status IN ({ph})"
        a: List = [source, *ACTIVE]
        if origin:
            q += " AND origin=?"
            a.append(origin)
        if operation:
            q += " AND operation=?"
            a.append(operation)
        return self.db.execute(q, a).fetchone()["c"]

    def next_due_in(self, source: int, origin: str = None, operation: str = None) -> Optional[float]:
        q = "SELECT MIN(next_attempt_at) m FROM jobs WHERE source_channel=? AND status IN (?, ?)"
        a: List = [source, QUEUED, RETRY_PENDING]
        if origin:
            q += " AND origin=?"
            a.append(origin)
        if operation:
            q += " AND operation=?"
            a.append(operation)
        m = self.db.execute(q, a).fetchone()["m"]
        return None if m is None else max(0.0, m - time.time())

    def ambiguous_jobs_for(self, source: int) -> List[Dict]:
        return [
            dict(r)
            for r in self.db.execute(
                "SELECT * FROM jobs WHERE source_channel=? AND status=? ORDER BY job_id ASC",
                (source, AMBIGUOUS),
            )
        ]

    def sources_with_work(self) -> List[int]:
        return [
            r[0]
            for r in self.db.execute(
                "SELECT DISTINCT source_channel FROM jobs WHERE status IN (?, ?) AND origin!='relay' "
                "AND next_attempt_at<=?",
                (QUEUED, RETRY_PENDING, time.time()),
            )
        ]

    def backlog(self, source: int) -> int:
        return self.db.execute(
            "SELECT COUNT(*) c FROM jobs WHERE source_channel=? AND origin!='relay' "
            "AND status IN (?, ?, ?)",
            (source, QUEUED, RETRY_PENDING, AMBIGUOUS),
        ).fetchone()["c"]

    def explain(self, job_id: int) -> Dict:
        dl = [dict(r) for r in self.db.execute("SELECT * FROM deliveries WHERE job_id=?", (job_id,))]
        bo = self.db.execute("SELECT * FROM bot_ops WHERE job_id=?", (job_id,)).fetchone()
        return {"job": self.get(job_id), "bot_op": dict(bo) if bo else None, "deliveries": dl}

    def stats(self, source: int = None) -> Dict[str, int]:
        q = "SELECT status, COUNT(*) c FROM jobs" + (" WHERE source_channel=?" if source else "") + " GROUP BY status"
        return {r["status"]: r["c"] for r in self.db.execute(q, (source,) if source else ())}

    def method_counts(self, source: int = None) -> Dict[str, int]:
        q = "SELECT last_method m, COUNT(*) c FROM jobs WHERE status=?" + (" AND source_channel=?" if source else "") + " GROUP BY last_method"
        a = (SUCCESS, source) if source else (SUCCESS,)
        return {(r["m"] or "none"): r["c"] for r in self.db.execute(q, a)}

    def timing(self, source: int = None) -> Dict[str, float]:
        q = "SELECT AVG(duration_s) a, MAX(duration_s) m, SUM(attempts) att FROM jobs WHERE duration_s IS NOT NULL" + (" AND source_channel=?" if source else "")
        r = self.db.execute(q, (source,) if source else ()).fetchone()
        return {"avg_s": round(r["a"] or 0, 2), "max_s": round(r["m"] or 0, 2), "attempts": r["att"] or 0}

    def list_jobs(self, statuses: Iterable[str], limit: int = 100) -> List[Dict]:
        st = list(statuses)
        return [
            dict(r)
            for r in self.db.execute(
                f"SELECT job_id, source_channel, source_message_id, operation, status, attempts, last_error "
                f"FROM jobs WHERE status IN ({','.join('?' * len(st))}) ORDER BY job_id LIMIT ?",
                (*st, limit),
            )
        ]


# ==============================================================================
# 5. ZERO-DOWNLOAD MEDIA DELIVERY SERVICE
# ==============================================================================

@dataclass
class DeliveryResult:
    status: str = RETRY_PENDING
    method: Optional[str] = None
    source_message_id: int = 0
    destination_message_ids: List[int] = field(default_factory=list)
    attempts: int = 0
    error: Optional[str] = None
    category: Optional[str] = None
    retry_delay: Optional[float] = None

    @property
    def ok(self) -> bool:
        return self.status == SUCCESS

    def success(self, method: str, ids: List[int]) -> "DeliveryResult":
        self.status, self.method, self.destination_message_ids, self.error = SUCCESS, method, ids, None
        return self

    def raise_unless_success(self):
        if self.status == SUCCESS:
            return
        r = self.error or self.category or "delivery failed"
        if self.status == SKIPPED:
            raise SkipJob(r)
        if self.status == FAILED_PERMANENT:
            raise PermanentFailure(r)
        if self.status == NEEDS_MANUAL_REVIEW:
            raise ManualReview(r)
        if self.status == AMBIGUOUS:
            raise AmbiguousSend(r)
        raise RetryJob(r, delay=self.retry_delay)

    def _fill(self, status: str, error: str, cat: Cat = None, delay: float = None):
        self.status, self.error, self.category, self.retry_delay = (
            status, error, (cat.value if cat else None), delay
        )
        return self


class MediaDeliveryService:
    """Server-side media/text sender with up to 3 fresh-fetch attempts for FILE_REFERENCE_EXPIRED."""
    MAX_FRESH_ATTEMPTS = 3

    def __init__(self, client, api: ApiCoordinator, opts: Dict):
        self.client = client
        self.api = api
        self.opts = opts

    async def refetch(self, chat, ids: List[int], allow_missing: bool = False) -> List:
        got = await self.api.call(lambda: self.client.get_messages(chat, ids=list(ids)), op="refetch")
        if not isinstance(got, list):
            got = [got]
        missing = [i for i, m in zip(ids, got) if m is None or getattr(m, "empty", False)]
        if missing and not allow_missing:
            raise SourceGone(f"source message(s) {missing} not found in {chat}")
        return [m for m in got if m is not None and not getattr(m, "empty", False)]

    async def deliver(self, *, source_chat, source_ids: List[int], destination,
                      captions: List[Optional[str]], reply_to: Optional[int] = None,
                      messages: Optional[List] = None) -> DeliveryResult:
        res = DeliveryResult(source_message_id=source_ids[0])
        try:
            msgs = messages if messages is not None else await self.refetch(source_chat, source_ids)
            if self.opts.get("respect_noforwards", True) and any(getattr(m, "noforwards", False) for m in msgs):
                raise ManualReview("protected content (noforwards); restriction not bypassed")

            # Treat MessageMediaWebPage as text so link previews send cleanly without TypeError
            if not any(has_sendable_media(m) for m in msgs):
                text = captions[0] if captions else None
                if not text:
                    return res._fill(SKIPPED, "nothing to forward (no media, no caption text)")
                ids = await self._send_text(destination, text, reply_to, res)
                return res.success("text", ids)

            return await self._media_flow(source_chat, [m.id for m in msgs], msgs, destination,
                                          captions, reply_to, res)
        except JobOutcome as o:
            return self._from_outcome(res, o)
        except Exception as e:
            return self._from_exception(res, e)

    async def _media_flow(self, chat, ids: List[int], msgs: List, dest,
                          captions: List[Optional[str]], reply_to: Optional[int],
                          res: DeliveryResult) -> DeliveryResult:
        current_msgs = msgs
        last_err = None
        last_cat = None
        for attempt in range(1, self.MAX_FRESH_ATTEMPTS + 1):
            if attempt > 1:
                log.warning("Media send failed (%s) -> fresh refetch %d/%d for %s",
                            last_cat.value if last_cat else "error", attempt, self.MAX_FRESH_ATTEMPTS, ids)
                current_msgs = await self.refetch(chat, ids)
                if not all(has_sendable_media(m) for m in current_msgs):
                    raise ManualReview("source message no longer contains the expected media")
            try:
                sent = await self._send_files(
                    dest, [m.media for m in current_msgs], captions, reply_to, res
                )
                method = "direct" if attempt == 1 else f"refreshed_media_{attempt}"
                return res.success(method, sent)
            except (JobOutcome, AmbiguousSend):
                raise
            except Exception as e:
                cat = classify(e)
                if cat not in (Cat.FILE_REF, Cat.MEDIA_INVALID):
                    raise
                last_err = e
                last_cat = cat
                res.category = cat.value
                res.error = type(e).__name__

        raise ManualReview(
            f"media rejected after {self.MAX_FRESH_ATTEMPTS} fresh-fetch attempts "
            f"({last_cat.value if last_cat else 'media_invalid'}: {type(last_err).__name__})"
        )

    @staticmethod
    def _ids(sent) -> List[int]:
        items = sent if isinstance(sent, (list, tuple)) else [sent]
        ids = [getattr(m, "id", None) for m in items]
        if not ids or any(i is None for i in ids):
            raise RuntimeError("Telegram returned no destination message id")
        return ids

    async def _send_text(self, dest, text: str, reply_to: Optional[int], res: DeliveryResult) -> List[int]:
        res.attempts += 1
        sent = await self.api.call(
            lambda: self.client.send_message(dest, text, reply_to=reply_to),
            idempotent=False, op="send_message",
        )
        return self._ids(sent)

    async def _send_files(self, dest, files: List, captions: List[Optional[str]],
                          reply_to: Optional[int], res: DeliveryResult) -> List[int]:
        res.attempts += 1
        single = len(files) == 1

        async def go(caps: List[Optional[str]]):
            cap = (caps[0] or None) if single else [c or "" for c in caps]
            payload = files[0] if single else files
            return await self.api.call(
                lambda: self.client.send_file(dest, payload, caption=cap, reply_to=reply_to),
                idempotent=False, op="send_file",
            )

        try:
            ids = self._ids(await go(captions))
        except Exception as e:
            if classify(e) is not Cat.CAPTION or not any(c and len(c) > 1024 for c in captions):
                raise
            # Reactive split after Telegram rejects long caption (preserves 4096 support when allowed)
            heads: List[Optional[str]] = []
            tails: List[str] = []
            for c in captions:
                if c and len(c) > 1024:
                    heads.append(c[:1024])
                    if c[1024:].strip():
                        tails.append(c[1024:])
                else:
                    heads.append(c)
            ids = self._ids(await go(heads))
            for tail in tails:
                ids += await self._send_text(dest, tail, reply_to, res)

        if self.opts.get("verify_destination_deep"):
            await self._verify(dest, ids)
        return ids

    async def _verify(self, dest, ids: List[int]):
        got = await self.api.call(lambda: self.client.get_messages(dest, ids=ids), op="verify")
        got = got if isinstance(got, list) else [got]
        if any(g is None for g in got):
            raise AmbiguousSend(f"destination verification failed for ids {ids}")

    def _from_outcome(self, res: DeliveryResult, o: JobOutcome) -> DeliveryResult:
        if isinstance(o, SkipJob):
            return res._fill(SKIPPED, o.reason)
        if isinstance(o, PermanentFailure):
            return res._fill(FAILED_PERMANENT, o.reason)
        if isinstance(o, ManualReview):
            return res._fill(NEEDS_MANUAL_REVIEW, o.reason)
        if isinstance(o, AmbiguousSend):
            return res._fill(AMBIGUOUS, o.reason)
        return res._fill(RETRY_PENDING, o.reason, delay=getattr(o, "delay", None))

    def _from_exception(self, res: DeliveryResult, e: Exception) -> DeliveryResult:
        cat = classify(e)
        msg = f"{cat.value}: {type(e).__name__}: {e}"[:500]
        if cat is Cat.PROTECTED:
            return res._fill(NEEDS_MANUAL_REVIEW, "protected content restricted by Telegram; not bypassed", cat)
        if cat in (Cat.PERMISSION, Cat.INVALID_DEST):
            return res._fill(NEEDS_MANUAL_REVIEW, msg, cat)
        if cat is Cat.DELETED:
            return res._fill(FAILED_PERMANENT, f"source message deleted/unavailable: {e}", cat)
        if cat is Cat.TOO_LARGE:
            return res._fill(NEEDS_MANUAL_REVIEW, f"file exceeds Telegram limits: {type(e).__name__}", cat)
        if cat in (Cat.FILE_REF, Cat.MEDIA_INVALID):
            return res._fill(NEEDS_MANUAL_REVIEW, f"media unusable after fresh-fetch retries: {msg}", cat)
        return res._fill(RETRY_PENDING, msg, cat)


# ==============================================================================
# 6. PER-MODE PROCESSING FLOWS
# ==============================================================================

@dataclass
class Outcome:
    method: str
    dest_channel: Optional[int] = None
    dest_ids: List[int] = field(default_factory=list)
    source_ids: List[int] = field(default_factory=list)


class Ctx:
    def __init__(self, store: JobStore, job_id: int, ns: str):
        self.store, self.job_id, self.ns = store, job_id, ns

    def get(self, k: str, default=None):
        return self.store.detail(self.job_id).get(f"{self.ns}:{k}", default)

    def set(self, **kv):
        self.store.update_detail(self.job_id, **{f"{self.ns}:{k}": v for k, v in kv.items()})


class Flows:
    def __init__(self, app: "App"):
        self.app = app

    @property
    def client(self):
        return self.app.client

    @property
    def api(self) -> ApiCoordinator:
        return self.app.api

    @property
    def store(self) -> JobStore:
        return self.app.store

    @property
    def media(self) -> MediaDeliveryService:
        return self.app.media

    @property
    def cfg(self) -> Dict:
        return self.app.cfg

    def st(self, name: str) -> float:
        return self.cfg["sleep_times"][name]

    @staticmethod
    def is_single(ch: Dict) -> bool:
        return bool(ch.get("direct_forward"))

    async def process_job(self, job: Dict, ch: Dict) -> Outcome:
        source, mid = job["source_channel"], job["source_message_id"]
        msg = (await self.media.refetch(source, [mid]))[0]
        if ch["direct_forward"]:
            return await self._direct(job, ch, msg)
        links = extract_bot_links(msg, ch["allowed_bots"])
        if links:
            bot, param = get_longest_parameter(links)
            return await self._bot_job(job, ch, bot, param)
        if ch["of_mode"]:
            info = extract_of_post_info(msg)
            if not info:
                raise SkipJob("OF mode: message has no media + channel link")
            try:
                await self._of_post(job, ch, source_chat=source, msg=msg, info=info, ctx_key=f"of:{mid}")
            except ChannelUnavailable as e:
                raise SkipJob(f"OF mode: channel not accessible ({e})")
            return self._finish(job, "of_post")
        raise SkipJob("no allowed bot link found in message")

    def _finish(self, job: Dict, method: str) -> Outcome:
        fails = self.store.detail(job["job_id"]).get("sub_failures") or {}
        if fails:
            raise ManualReview(
                f"{len(fails)} sub-operation(s) failed: "
                + "; ".join(f"{k}: {v}" for k, v in list(fails.items())[:5])
            )
        return Outcome(method, source_ids=[job["source_message_id"]])

    def _note_sub_failure(self, jid: int, key: str, reason: str):
        d = self.store.detail(jid).get("sub_failures") or {}
        d[key] = reason[:300]
        self.store.update_detail(jid, sub_failures=d)

    async def album_members(self, chat, msg) -> List:
        gid = getattr(msg, "grouped_id", None)
        if not gid:
            return [msg]
        ids = list(range(max(1, msg.id - 9), msg.id + 10))
        got = await self.media.refetch(chat, ids, allow_missing=True)
        album = sorted((m for m in got if getattr(m, "grouped_id", None) == gid), key=lambda m: m.id)
        return album or [msg]

    async def copy(self, job: Dict, source_chat, msgs: List, dest: int, no_captions: bool,
                   reply_to: Optional[int]) -> Outcome:
        caps = [None if no_captions else (clean_caption(msg_text(m)) or None) for m in msgs]
        self.store.update_detail(job["job_id"], expected=len(msgs))
        res = await self.media.deliver(
            source_chat=source_chat,
            source_ids=[m.id for m in msgs],
            messages=msgs,
            destination=dest,
            captions=caps,
            reply_to=reply_to,
        )
        res.raise_unless_success()
        if len(msgs) > 1:
            self.store.update_detail(job["job_id"], album_ids=[m.id for m in msgs])
        log.info("Delivered %s via %s -> %s", [m.id for m in msgs], res.method, res.destination_message_ids)
        return Outcome(res.method, dest, res.destination_message_ids, [m.id for m in msgs])

    # ---- Mode 1: direct_forward ----
    async def _direct(self, job: Dict, ch: Dict, msg) -> Outcome:
        source = job["source_channel"]
        members = await self.album_members(source, msg)
        fwd = [m for m in members if should_forward(m)]
        if not fwd:
            raise SkipJob("action/sticker/poll/empty message")
        return await self.copy(job, source, fwd, ch["destination_channel"], ch["no_captions"], None)

    # ---- Mode 2: bot deep links ----
    async def _bot_job(self, job: Dict, ch: Dict, bot: str, param: str) -> Outcome:
        jid, source = job["job_id"], job["source_channel"]
        self.store.bot_op(jid, bot, param)
        if self.store.param_done(source, bot, param, jid):
            raise SkipJob("duplicate start parameter already processed successfully")
        earlier = self.store.param_pending_before(source, bot, param, jid)
        if earlier:
            raise RetryJob(f"same bot parameter still being processed by job {earlier}", delay=120)
        async with self.app.bot_lock(bot):
            return await self._bot_conversation(job, ch, bot, param)

    async def _find_sent_start(self, bot: str, param: str, since_id: int):
        want = f"/start {param}".strip()
        msgs = await self.api.call(lambda: self._collect(bot, since_id, 20), op="bot_reconcile")
        for m in msgs:
            if getattr(m, "out", False) and (getattr(m, "raw_text", "") or "").strip() == want:
                return m
        return None

    async def _collect(self, chat, min_id: int, limit: int, **kw):
        return [m async for m in self.client.iter_messages(chat, min_id=min_id, reverse=True, limit=limit, **kw)]

    async def _bot_conversation(self, job: Dict, ch: Dict, bot: str, param: str) -> Outcome:
        jid = job["job_id"]
        bc = self.cfg["bot"]
        ent = await self.api.call(lambda: self.client.get_entity(bot), op="get_bot")
        peer_id = normalize_peer_id(ent.id)
        op = self.store.bot_op(jid, bot, param)

        if op["state"] in ("NEW", "SENDING"):
            if op["state"] == "NEW":
                last = await self.api.call(lambda: self.client.get_messages(bot, limit=1), op="bot_cursor")
                cur = last[0].id if last else 0
                self.store.bot_op_update(jid, last_observed_id=cur, last_processed_id=cur, state="SENDING")
            else:
                found = await self._find_sent_start(bot, param, op["last_observed_id"])
                if found:
                    log.info("Reconciled: /start was already sent (msg %s); NOT resending", found.id)
                    self.store.bot_op_update(
                        jid, command_msg_id=found.id, command_sent_at=time.time(), state="COMMAND_SENT"
                    )
                    await self._try_delete(bot, [found.id])
            if self.store.bot_op(jid)["state"] == "SENDING":
                try:
                    sent = await self.api.call(
                        lambda: self.client.send_message(bot, f"/start {param}"),
                        idempotent=False, op="bot_start",
                    )
                except AmbiguousSend as e:
                    raise RetryJob(f"ambiguous /start; will reconcile before resend: {e.reason}", delay=30)
                self.store.bot_op_update(
                    jid, command_msg_id=sent.id, command_sent_at=time.time(), state="COMMAND_SENT"
                )
                log.info("Sent /start to %s", bot)
                await self.app.sleep(self.st("delete_sent_message_after"))
                await self._try_delete(bot, [sent.id])
        op = self.store.bot_op(jid)

        self.store.bot_op_update(jid, state="COLLECTING")
        timeout = self.st("bot_file_wait_timeout") if op["empty_rounds"] == 0 else bc["late_wait_timeout"]
        interval = max(self.st("bot_check_interval"), 2)
        loop = asyncio.get_running_loop()
        last_activity = loop.time()
        while True:
            if self.app.stopping:
                raise RetryJob("shutdown requested", delay=0)
            if loop.time() - last_activity >= timeout:
                break
            for unit in await self._read_units(bot, jid, bc):
                if await self._handle_unit(job, ch, ent, peer_id, unit):
                    self.store.bot_op_incr(jid, "files_received")
                    last_activity = loop.time()
                self.store.bot_op_update(jid, last_processed_id=max(m.id for m in unit))
            self.store.heartbeat(jid)
            await self.app.sleep(interval)

        op = self.store.bot_op(jid)
        if op["files_received"] == 0:
            self.store.bot_op_incr(jid, "empty_rounds")
            rounds = op["empty_rounds"] + 1
            if rounds < bc["max_empty_rounds"]:
                raise RetryJob("no bot response yet; waiting (the /start is NOT resent)", delay=60)
            self.store.bot_op_update(jid, state="TIMEOUT")
            if bc["allow_resend_after_timeout"]:
                self.store.bot_op_update(jid, state="NEW", empty_rounds=0)
                raise RetryJob("bot silent; resend explicitly allowed by config", delay=60)
            raise ManualReview(
                f"bot sent nothing after {rounds} collection rounds; /start was sent once and not repeated"
            )
        self.store.bot_op_update(jid, state="DONE")
        return self._finish(job, "bot")

    async def _read_units(self, bot: str, jid: int, bc: Dict) -> List[List]:
        cursor = self.store.bot_op(jid)["last_processed_id"]
        msgs = await self.api.call(lambda: self._collect(bot, cursor, bc["page_limit"]), op="bot_read")
        if msgs:
            self.store.bot_op_update(jid, last_observed_id=max(m.id for m in msgs))
        units: List[List] = []
        for m in msgs:
            if units and getattr(m, "grouped_id", None) and units[-1][-1].grouped_id == m.grouped_id:
                units[-1].append(m)
            else:
                units.append([m])
        if units and getattr(units[-1][-1], "grouped_id", None):
            dt = getattr(units[-1][-1], "date", None)
            if dt is not None:
                age = (datetime.now(timezone.utc) - dt).total_seconds()
                if age < bc["album_settle_seconds"]:
                    units.pop()
        return units

    async def _handle_unit(self, job: Dict, ch: Dict, ent, peer_id: int, unit: List) -> bool:
        jid, dest = job["job_id"], ch["destination_channel"]
        of_mode = ch["of_mode"]
        unit = [m for m in unit if not getattr(m, "out", False)]
        if not unit:
            return False
        first = unit[0]
        ids = [m.id for m in unit]
        if self.store.delivered(peer_id, first.id, dest):
            await self._try_delete(ent, ids)
            return False
        try:
            if len(unit) == 1:
                m = first
                if not (of_mode and has_sendable_media(m)):
                    info = extract_channel_link(m)
                    if info:
                        log.info("Bot sent channel link: %s", info)
                        await self._bot_channel_link(job, ch, info)
                        self.store.record_delivery(peer_id, m.id, dest, [None], "bot_channel_link", jid)
                        await self._try_delete(ent, ids)
                        return True
                if getattr(m, "sticker", None):
                    await self._try_delete(ent, ids)
                    return False
                if has_sendable_media(m):
                    if of_mode:
                        info = extract_of_post_info(m)
                        if info:
                            try:
                                await self._of_post(
                                    job, ch, source_chat=ent, msg=m, info=info, ctx_key=f"of:{m.id}"
                                )
                            except ChannelUnavailable:
                                pass
                            self.store.record_delivery(peer_id, m.id, dest, [None], "bot_of_post", jid)
                            await self._try_delete(ent, ids)
                            return True
                    await self._bot_copy(job, ch, ent, peer_id, [m])
                    await self._try_delete(ent, ids)
                    return True
                text = (msg_text(m) or "").lower()
                if text:
                    if any(k in text for k in ("start", "welcome", "choose", "select", "press", "menu")):
                        await self._try_delete(ent, ids)
                        return False
                    if should_forward(m):
                        await self._bot_copy(job, ch, ent, peer_id, [m])
                        await self._try_delete(ent, ids)
                        return True
                return False
            media_unit = [m for m in unit if has_sendable_media(m) and should_forward(m)]
            if media_unit:
                await self._bot_copy(job, ch, ent, peer_id, media_unit)
            await self._try_delete(ent, ids)
            return True
        except (PermanentFailure, ManualReview) as e:
            self._note_sub_failure(jid, f"bot_msg_{first.id}", e.reason)
            return True
        except SkipJob:
            return False

    async def _bot_copy(self, job: Dict, ch: Dict, ent, peer_id: int, msgs: List):
        out = await self.copy(job, ent, msgs, ch["destination_channel"], ch["no_captions"], None)
        for m in msgs:
            self.store.record_delivery(peer_id, m.id, ch["destination_channel"], out.dest_ids, "bot", job["job_id"])
        self.store.bot_op_incr(job["job_id"], "files_delivered", len(msgs))

    async def _try_delete(self, peer, ids: List[int]):
        try:
            await self.api.call(lambda: self.client.delete_messages(peer, ids), op="delete")
        except Exception:
            pass

    # ---- External channel join/leave (leaves ONLY if this job actually joined) ----
    @asynccontextmanager
    async def joined(self, link_type: str, link_value: str, ctx: Ctx):
        ent = None
        try:
            ent, newly_joined = await self._join(link_type, link_value)
            if newly_joined:
                ctx.set(joined_by_job=True)
            await self.app.sleep(self.st("join_wait"))
            yield ent
        finally:
            if ent is not None and ctx.get("joined_by_job", False):
                await self._leave(ent)

    async def _join(self, link_type: str, link_value: str) -> Tuple[Any, bool]:
        from telethon import functions
        from telethon.tl.functions.messages import CheckChatInviteRequest, ImportChatInviteRequest
        c, api = self.client, self.api
        try:
            if link_type == "public":
                newly_joined = True
                try:
                    await api.call(lambda: c(functions.channels.JoinChannelRequest(link_value)), op="join")
                except Exception as e:
                    if "ALREADY" not in error_names(e):
                        raise
                    newly_joined = False
                ent = await api.call(lambda: c.get_entity(link_value), op="get_entity")
                return ent, newly_joined

            try:
                res = await api.call(lambda: c(ImportChatInviteRequest(link_value)), op="join_invite")
            except Exception as e:
                if "ALREADY" not in error_names(e):
                    raise
                inv = await api.call(lambda: c(CheckChatInviteRequest(link_value)), op="check_invite")
                ent = getattr(inv, "chat", None) or getattr(inv, "channel", None)
                if not ent:
                    raise ChannelUnavailable("already a member but entity could not be resolved")
                return ent, False

            chats = getattr(res, "chats", None)
            if chats:
                return chats[0], True

            updates_obj = getattr(res, "updates", None)
            items = getattr(updates_obj, "updates", updates_obj)
            if items is not None:
                if not isinstance(items, (list, tuple)):
                    items = [items]
                for upd in items:
                    channel_id = getattr(upd, "channel_id", None)
                    if channel_id:
                        try:
                            ent = await api.call(lambda cid=channel_id: c.get_entity(cid), op="get_entity")
                            return ent, True
                        except Exception:
                            pass
            try:
                inv = await api.call(lambda: c(CheckChatInviteRequest(link_value)), op="check_invite_after_join")
                ent = getattr(inv, "chat", None) or getattr(inv, "channel", None)
                if ent:
                    return ent, True
            except Exception:
                pass
            try:
                await api.call(lambda: c.get_dialogs(limit=15), op="refresh_dialogs")
                inv = await api.call(lambda: c(CheckChatInviteRequest(link_value)), op="check_invite_after_dialogs")
                ent = getattr(inv, "chat", None) or getattr(inv, "channel", None)
                if ent:
                    return ent, True
            except Exception:
                pass
            raise ChannelUnavailable("joined but no resolvable channel entity returned")
        except (ChannelUnavailable, JobOutcome):
            raise
        except Exception as e:
            n = error_names(e)
            if "CHANNELS_TOO_MUCH" in n:
                raise ManualReview("account has joined too many channels/groups; leave some and requeue")
            if any(t in n for t in _UNAVAILABLE):
                raise ChannelUnavailable(n.split()[0])
            if classify(e) is Cat.INVALID_DEST:
                raise ChannelUnavailable(str(e)[:120])
            raise

    async def _leave(self, ent):
        from telethon import functions
        pid = normalize_peer_id(getattr(ent, "id", 0))
        if pid in self.app.configured_peer_ids:
            log.info("Not leaving %s: it is one of the configured channels", pid)
            return
        try:
            await self.app.sleep(2)
            await self.api.call(lambda: self.client(functions.channels.LeaveChannelRequest(ent)), op="leave")
            log.info("Left channel %s", getattr(ent, "title", pid))
        except Exception as e:
            log.warning("Could not leave channel: %s", e)
        finally:
            log.info("Cooling down %ss after leaving", self.st("after_leave_cooldown"))
            await self.app.sleep(self.st("after_leave_cooldown"))

    async def _bot_channel_link(self, job: Dict, ch: Dict, info: Tuple[str, str]):
        link_type, value = info
        dest, jid = ch["destination_channel"], job["job_id"]
        ctx = Ctx(self.store, jid, f"chan:{value}")
        try:
            async with self.joined(link_type, value, ctx) as ent:
                topic = None
                if ch["use_forum_topics"]:
                    title = getattr(ent, "title", None) or value
                    url = f"https://t.me/+{value}" if link_type == "private" else f"https://t.me/{value.lstrip('@')}"
                    topic = await self._topic_for(ctx, dest, title, source_url=url)
                await self._relay(job, ent, dest, ch["no_captions"], topic, ctx)
        except ChannelUnavailable as e:
            log.error("External channel %s unavailable: %s", value, e)

    async def _relay(self, job: Dict, ent, dest: int, no_captions: bool, topic: Optional[int], ctx: Ctx):
        ext_id = normalize_peer_id(getattr(ent, "id", 0))
        op = f"relay:{dest}:{topic or 0}"
        size = self.cfg["batch_processing"]["batch_size"]
        cursor, finished, rounds = ctx.get("scan_cursor", 0), ctx.get("scan_done", False), 0
        meta = {"dest": dest, "topic": topic, "no_captions": no_captions}
        while True:
            if self.app.stopping:
                raise RetryJob("shutdown requested", delay=0)
            if not finished:
                msgs = await self.api.call(lambda: self._collect(ent, cursor, size), op="scan_external")
                for m in msgs:
                    self.store.enqueue(
                        ext_id, m.id, "relay", mode="relay", operation=op,
                        grouped_id=getattr(m, "grouped_id", None), detail=dict(meta),
                    )
                    cursor = m.id
                ctx.set(scan_cursor=cursor)
                if len(msgs) < size:
                    finished = True
                    ctx.set(scan_done=True)
            while True:
                j = self.store.claim_next(ext_id, "relay-worker", origin="relay", operation=op)
                if not j:
                    break
                await self.app.execute_job(
                    j, lambda j=j: self._relay_one(j, ent, dest, no_captions, topic),
                    single=True, dest=dest, reply_to=topic,
                )
                self.store.heartbeat(job["job_id"])
                await self.app.sleep(self.st("between_bot_channel_messages"))
            if finished:
                if not self.store.active_count(ext_id, "relay", op):
                    break
                rounds += 1
                if rounds > self.cfg["jobs"]["relay_inline_rounds"]:
                    raise RetryJob(
                        f"{self.store.active_count(ext_id, 'relay', op)} relayed item(s) pending retry",
                        delay=300,
                    )
                await self.app.sleep(min(self.store.next_due_in(ext_id, "relay", op) or 30, 120))
        bad = self.store.count_status(ext_id, (FAILED_PERMANENT, NEEDS_MANUAL_REVIEW), op)
        if bad:
            self._note_sub_failure(
                job["job_id"], f"relay:{ext_id}", f"{bad} relayed message(s) failed in {ext_id}"
            )

    async def _relay_one(self, j: Dict, ent, dest: int, no_captions: bool, topic: Optional[int]) -> Outcome:
        msg = (await self.media.refetch(ent, [j["source_message_id"]]))[0]
        members = await self.album_members(ent, msg)
        fwd = [m for m in members if should_forward(m)]
        if not fwd:
            raise SkipJob("action/sticker/poll/empty message")
        return await self.copy(j, ent, fwd, dest, no_captions, topic)

    # ---- Forum topics ----
    async def _topic_for(self, ctx: Ctx, dest: int, title: str, source_url: Optional[str] = None) -> int:
        tid = ctx.get("topic_id")
        if not tid:
            if ctx.get("topic_create_started"):
                tid = await self._find_topic(dest, title)
            if not tid:
                ctx.set(topic_create_started=True)
                tid = await self._create_topic(dest, title)
            ctx.set(topic_id=tid)
        if source_url and not ctx.get("source_sent"):
            await self.api.call(
                lambda: self.client.send_message(dest, f"**Source**: {source_url}", reply_to=tid),
                idempotent=False, op="topic_source",
            )
            ctx.set(source_sent=True)
            await self.app.sleep(1)
        return tid

    async def _create_topic(self, dest: int, title: str) -> int:
        from telethon.tl.functions.messages import CreateForumTopicRequest
        rid = random.randint(1, 2 ** 63 - 1)
        res = await self.api.call(
            lambda: self.client(CreateForumTopicRequest(peer=dest, title=title[:128], random_id=rid)),
            idempotent=False, op="create_topic",
        )
        for upd in getattr(res, "updates", []):
            if hasattr(upd, "message") and hasattr(upd.message, "id"):
                log.info("Created forum topic %r -> %s", title, upd.message.id)
                return upd.message.id
        raise RuntimeError("forum topic created but id not found in response")

    async def _find_topic(self, dest: int, title: str) -> Optional[int]:
        from telethon.tl.functions.messages import GetForumTopicsRequest
        try:
            r = await self.api.call(
                lambda: self.client(
                    GetForumTopicsRequest(
                        peer=dest, offset_date=0, offset_id=0, offset_topic=0, limit=100, q=title[:128]
                    )
                ),
                op="find_topic",
            )
            for t in getattr(r, "topics", []):
                if getattr(t, "title", None) == title[:128]:
                    return t.id
        except Exception as e:
            log.warning("Topic lookup failed: %s", e)
        return None

    # ---- Mode 3: of_mode ----
    async def _of_post(self, job: Dict, ch: Dict, *, source_chat, msg, info: Tuple[str, str, str], ctx_key: str):
        name, ltype, lvalue = info
        dest, use_forum, no_caps = ch["destination_channel"], ch["use_forum_topics"], ch["no_captions"]
        jid = job["job_id"]
        ctx = Ctx(self.store, jid, ctx_key)
        if ctx.get("done"):
            return
        log.info("OF mode: %r (%s: %s) forum=%s", name, ltype, lvalue, use_forum)
        async with self.joined(ltype, lvalue, ctx) as ent:
            try:
                await self.api.call(lambda: self._collect(ent, 0, 1), op="of_check")
            except JobOutcome:
                raise
            except Exception as e:
                if classify(e) in (Cat.PERMISSION, Cat.PROTECTED, Cat.INVALID_DEST, Cat.DELETED):
                    raise ChannelUnavailable(f"not readable: {error_names(e).split()[0]}")
                raise
            topic = await self._topic_for(ctx, dest, name) if use_forum else None
            if not ctx.get("cover_done"):
                res = await self.media.deliver(
                    source_chat=source_chat, source_ids=[msg.id], messages=[msg],
                    destination=dest, captions=[name], reply_to=topic,
                )
                res.raise_unless_success()
                ctx.set(cover_done=True, cover_ids=res.destination_message_ids)
                self.store.record_delivery(
                    job["source_channel"], msg.id, dest, res.destination_message_ids, "of_cover", jid
                )
            if not use_forum and not ctx.get("pinned"):
                await self._pin_cover(dest, (ctx.get("cover_ids") or [None])[0])
                ctx.set(pinned=True)
            await self.app.sleep(2)
            await self._relay(job, ent, dest, no_caps, topic, ctx)
            ctx.set(done=True)

    async def _pin_cover(self, dest: int, msg_id: Optional[int]):
        if not msg_id:
            return
        try:
            await self.api.call(lambda: self.client.pin_message(dest, msg_id, notify=False), op="pin")
            await self.app.sleep(2)
            recent = await self.api.call(lambda: self.client.get_messages(dest, limit=5), op="pin_cleanup")
            for svc in recent:
                if svc and getattr(svc, "action", None) and "PinMessage" in type(svc.action).__name__:
                    await self.api.call(lambda: self.client.delete_messages(dest, svc.id), op="delete")
                    break
        except Exception as e:
            log.warning("Could not pin cover (admin rights needed?): %s", e)


# ==============================================================================
# 7. APPLICATION SCHEDULER, LIVE MONITOR & SUPERVISOR
# ==============================================================================

class App:
    def __init__(self, client, cfg: Dict, store: JobStore):
        self.client = client
        self.cfg = cfg
        self.store = store
        self.stopping = False
        self.user_stop = False
        self._stop = asyncio.Event()
        self.wake = asyncio.Event()
        self._handler_registered = False
        j = cfg["jobs"]
        self.api = ApiCoordinator(cfg["speed_profile"], j["inline_flood_max_seconds"], j["max_flood_retries"])
        self.media = MediaDeliveryService(client, self.api, cfg["media"])
        self.flows = Flows(self)
        self.channels: Dict[int, Dict] = {}
        self.configured_peer_ids: set = set()
        self._bot_locks: Dict[str, asyncio.Lock] = {}
        self.last_served: Dict[int, float] = {}
        self.scan_block: Dict[int, float] = {}
        self._last_active_channel: Optional[int] = None
        self._apply_channels(cfg)

    async def sleep(self, seconds: float):
        if seconds <= 0:
            return
        try:
            await asyncio.wait_for(self._stop.wait(), timeout=seconds)
        except asyncio.TimeoutError:
            pass

    def request_stop(self, user: bool = True):
        if user:
            self.user_stop = True
        if not self.stopping:
            log.info("Shutdown requested - finishing safely")
        self.stopping = True
        self._stop.set()
        self.wake.set()

    def bot_lock(self, bot: str) -> asyncio.Lock:
        return self._bot_locks.setdefault(bot.lower(), asyncio.Lock())

    @staticmethod
    def mode_of(ch: Dict) -> str:
        return "direct_forward" if ch["direct_forward"] else ("of" if ch["of_mode"] else "bot")

    def _apply_channels(self, cfg: Dict):
        self.channels = {}
        self.configured_peer_ids = set()
        for c in cfg["channels"]:
            src = normalize_peer_id(c["source_channel"])
            dst = normalize_peer_id(c["destination_channel"])
            ch = dict(c, source_channel=src, destination_channel=dst)
            self.channels[src] = ch
            self.configured_peer_ids.update((src, dst))
            self.store.init_range(src, ch.get("start_message_id") or 0, ch.get("end_message_id") or 0)

    # ---- Job Execution & Per-Channel Ambiguous Reconciliation ----
    async def _last_id(self, chat) -> int:
        msgs = await self.api.call(lambda: self.client.get_messages(chat, limit=1), op="dest_marker")
        return msgs[0].id if msgs else 0

    async def _heartbeat(self, jid: int):
        try:
            while True:
                await asyncio.sleep(max(5, self.store.lease / 3))
                self.store.heartbeat(jid)
        except asyncio.CancelledError:
            pass

    async def execute_job(self, job: Dict, factory, *, single: bool, dest=None, reply_to=None):
        jid, t0 = job["job_id"], time.time()
        self.store.mark_processing(jid)
        hb = asyncio.create_task(self._heartbeat(jid))
        try:
            if single:
                pre = await self._last_id(dest)
                self.store.update_detail(jid, dest=dest, dest_pre_id=pre, reply_to=reply_to, send_started=True)
            out = await asyncio.wait_for(factory(), self.cfg["jobs"]["timeout_seconds"])
            self.store.complete(
                jid, out.method, out.dest_channel, out.dest_ids or None,
                source_ids=out.source_ids or None, duration=time.time() - t0,
            )
        except asyncio.CancelledError:
            raise
        except Exception as e:
            self._record_failure(job, e, single, time.time() - t0)
        finally:
            hb.cancel()

    def _record_failure(self, job: Dict, e: Exception, single: bool, dt: float):
        jid = job["job_id"]
        if isinstance(e, JobOutcome):
            o = e
        elif isinstance(e, (asyncio.TimeoutError, TimeoutError)) and single:
            o = AmbiguousSend("job timed out while delivering")
        elif isinstance(e, SourceGone):
            o = PermanentFailure(f"source message deleted or unavailable: {e}")
        else:
            log.error("Job %s unexpected error: %s", jid, e, exc_info=True)
            r = self.media._from_exception(DeliveryResult(), e)
            try:
                r.raise_unless_success()
                o = RetryJob(str(e))
            except JobOutcome as o2:
                o = o2

        reason = (o.reason or type(o).__name__)[:500]
        if not isinstance(o, AmbiguousSend):
            try:
                self.store.update_detail(jid, send_started=False)
            except Exception:
                pass
        if isinstance(o, SkipJob):
            log.info("Job %s skipped: %s", jid, reason)
            self.store.skip(jid, reason, dt)
        elif isinstance(o, PermanentFailure):
            log.error("Job %s FAILED permanently: %s", jid, reason)
            self.store.fail_permanent(jid, reason, dt)
        elif isinstance(o, ManualReview):
            log.error("Job %s needs MANUAL REVIEW: %s", jid, reason)
            self.store.needs_manual(jid, reason, dt)
        elif isinstance(o, AmbiguousSend):
            if single:
                log.warning("Job %s outcome AMBIGUOUS (%s) - will reconcile before retry", jid, reason)
                self.store.mark_ambiguous(jid, reason)
            else:
                self.store.retry_later(jid, reason, 30)
        else:
            delay = getattr(o, "delay", None)
            delay = retry_backoff(job["attempts"]) if delay is None else delay
            log.warning("Job %s will retry in %.0fs: %s", jid, delay, reason)
            self.store.retry_later(jid, reason, delay)

    async def reconcile_job(self, job: Dict):
        jid = job["job_id"]
        d = self.store.detail(jid)
        dest, pre = d.get("dest"), d.get("dest_pre_id")
        if dest is None or pre is None:
            return self.store.needs_manual(jid, "ambiguous send without destination journal; verify manually")
        expected = int(d.get("expected", 1))
        try:
            after = await self.api.call(lambda: self.flows._collect(dest, pre, 200), op="reconcile")
        except RetryJob:
            return
        sent = [m for m in after if getattr(m, "out", False) and not getattr(m, "action", None)]
        if not sent:
            log.info("Job %s reconciled: nothing delivered, safe to retry", jid)
            self.store.requeue(jid, "reconciled: nothing found at destination, safe to retry")
        elif len(sent) >= expected:
            ids = [m.id for m in sent[:expected]]
            log.info("Job %s reconciled: delivery found at destination %s", jid, ids)
            src_ids = d.get("album_ids") or [job["source_message_id"]]
            self.store.complete(jid, "reconciled_after_ambiguous_send", dest, ids, source_ids=src_ids)
        else:
            self.store.needs_manual(jid, f"partial delivery found at destination ({len(sent)}/{expected}); verify")

    async def reconcile_channel(self, src: int):
        """Resolve ambiguous jobs strictly inside the locked channel before its next job runs."""
        for j in self.store.ambiguous_jobs_for(src):
            if self.stopping:
                return
            await self.reconcile_job(j)

    # ---- Scanning & Live Monitoring ----
    async def scan_batch(self, ch: Dict) -> int:
        src = ch["source_channel"]
        size = self.cfg["batch_processing"]["batch_size"]
        start, end = ch.get("start_message_id") or 0, ch.get("end_message_id") or 0
        self.store.init_range(src, start, end)
        cp = self.store.checkpoint(src)
        if cp.get("scan_finished"):
            return 0
        floor = max(start - 1 if start else 0, cp.get("last_scanned_id", 0))
        kw = {"max_id": end + 1} if end else {}
        msgs = await self.api.call(lambda: self.flows._collect(src, floor, size, **kw), op="scan")
        mode = self.mode_of(ch)
        for m in msgs:
            self.store.enqueue(src, m.id, "historical", mode=mode, grouped_id=getattr(m, "grouped_id", None))
        finished = len(msgs) < size
        self.store.set_scanned(src, msgs[-1].id if msgs else floor, finished=finished)
        log.info("Scanned %d message(s) of %s (cursor %s%s)", len(msgs), src,
                 msgs[-1].id if msgs else floor, ", range fully scanned" if finished else "")
        return len(msgs)

    async def gap_scan(self, ch: Dict):
        """Poll from live_high_water and advance it safely (only place that updates live_high_water)."""
        src = ch["source_channel"]
        size = self.cfg["batch_processing"]["batch_size"]
        hw = self.store.checkpoint(src).get("live_high_water", 0)
        if not hw:
            last = await self.api.call(lambda: self.client.get_messages(src, limit=1), op="gap_init")
            self.store.set_live_high_water(src, last[0].id if last else 1)
            return
        queued_total = 0
        while not self.stopping:
            msgs = await self.api.call(lambda: self.flows._collect(src, hw, size), op="gap_scan")
            for m in msgs:
                gid = getattr(m, "grouped_id", None)
                nb = time.time() + (self.cfg["jobs"]["album_settle_seconds"] if gid else 0)
                if self.store.enqueue(src, m.id, "live", mode=self.mode_of(ch), grouped_id=gid, not_before=nb):
                    queued_total += 1
                hw = m.id
            if msgs:
                self.store.set_live_high_water(src, hw)
            if len(msgs) < size:
                break
        if queued_total:
            log.info("Gap poll queued %d message(s) for %s", queued_total, src)
            self.wake.set()

    def register_live_handler(self):
        if self._handler_registered:
            return
        from telethon import events

        @self.client.on(events.NewMessage())
        async def on_new(event):
            try:
                pid = normalize_peer_id(event.chat_id)
                ch = self.channels.get(pid)
                if not ch or not ch.get("monitor_new", True):
                    return
                m = event.message
                gid = getattr(m, "grouped_id", None)
                nb = time.time() + (self.cfg["jobs"]["album_settle_seconds"] if gid else 0)
                # Enqueue only; never advance live_high_water here so out-of-order/missed messages are caught by gap_scan
                if self.store.enqueue(pid, m.id, "live", mode=self.mode_of(ch), grouped_id=gid, not_before=nb):
                    log.info("Live message %s from %s queued", m.id, pid)
                    self.wake.set()
            except Exception as e:
                log.error("Live handler error: %s", e, exc_info=True)

        self._handler_registered = True

    # ---- Strict Channel-by-Channel Scheduling ----
    def _needs_scan(self, src: int, now: float) -> bool:
        return (
            not self.store.checkpoint(src).get("scan_finished")
            and self.scan_block.get(src, 0) <= now
        )

    def _pick_source(self) -> Optional[int]:
        now = time.time()
        work = set(self.store.sources_with_work())
        cands = []
        for src, ch in self.channels.items():
            if not ch["enabled"]:
                continue
            has_ambig = bool(self.store.ambiguous_jobs_for(src))
            if src in work or has_ambig or self._needs_scan(src, now):
                cands.append(src)
        if not cands:
            return None
        return min(cands, key=lambda s: self.last_served.get(s, 0))

    async def process_channel_until_drained(self, src: int):
        """Hold lock on `src` until all currently eligible work and range scans complete.
        Releases lock immediately if remaining jobs are parked in future RETRY_PENDING."""
        if self._last_active_channel is not None and self._last_active_channel != src:
            await self.sleep(self.cfg["sleep_times"]["between_channels"])
        self._last_active_channel = src

        ch = self.channels[src]
        bp = self.cfg["batch_processing"]
        while not self.stopping and self.channels.get(src, {}).get("enabled"):
            await self.reconcile_channel(src)

            if self._needs_scan(src, time.time()) and self.store.backlog(src) < bp["batch_size"]:
                try:
                    await self.scan_batch(ch)
                except RetryJob as r:
                    self.scan_block[src] = time.time() + (r.delay or 60)
                    log.warning("Scan of %s deferred: %s", src, r.reason)
                except Exception as e:
                    self.scan_block[src] = time.time() + 120
                    log.error("Scan of %s failed: %s", src, e, exc_info=True)

            job = self.store.claim_next(src, f"worker-{os.getpid()}")
            if not job:
                # If more scan pages remain and scan isn't deferred, keep draining
                if self._needs_scan(src, time.time()):
                    continue
                break

            log.info("[%s] job %s (msg %s, origin %s, attempt %s)",
                     src, job["job_id"], job["source_message_id"], job["origin"], job["attempts"])
            await self.execute_job(
                job,
                lambda j=job: self.flows.process_job(j, ch),
                single=Flows.is_single(ch),
                dest=ch["destination_channel"],
            )
            self.last_served[src] = time.time()
            await self.sleep(self.cfg["sleep_times"]["between_messages"])

        self.last_served[src] = time.time()

    async def worker_loop(self):
        last_idle_poll = 0.0
        while not self.stopping:
            src = self._pick_source()
            if src is None:
                now = time.time()
                if now - last_idle_poll >= 60:
                    last_idle_poll = now
                    for ch in self.channels.values():
                        if self.stopping:
                            break
                        if ch["enabled"] and ch.get("monitor_new", True):
                            try:
                                await self.gap_scan(ch)
                            except Exception as e:
                                log.warning("Idle gap poll failed for %s: %s", ch["source_channel"], e)
                    if self._pick_source() is not None:
                        continue
                self.wake.clear()
                try:
                    await asyncio.wait_for(self.wake.wait(), timeout=5)
                except asyncio.TimeoutError:
                    pass
                continue

            try:
                await self.process_channel_until_drained(src)
            except asyncio.CancelledError:
                raise
            except Exception as e:
                log.error("Channel %s worker error: %s", src, e, exc_info=True)
                await self.sleep(10)

    # ---- Startup Entity Resolution & Lifecycle ----
    async def setup_channels(self):
        unresolved = []
        for src, ch in self.channels.items():
            for cid in (src, ch["destination_channel"]):
                try:
                    await self.api.call(lambda c=cid: self.client.get_input_entity(c), op="resolve_entity")
                except Exception:
                    unresolved.append(cid)
        if unresolved:
            try:
                async for _ in self.client.iter_dialogs():
                    pass
            except Exception as e:
                log.warning("Silent dialog cache pass encountered error: %s", e)
            for cid in set(unresolved):
                try:
                    await self.api.call(lambda c=cid: self.client.get_input_entity(c), op="resolve_entity")
                except Exception as e:
                    log.error("Cannot resolve channel %s: %s", cid, e)

    async def run(self):
        self.stopping = False
        self._stop.clear()
        n = self.store.recover_abandoned(force=True)
        if n:
            log.info("Recovered %d abandoned job(s) from previous run", n)
        await self.setup_channels()
        self.register_live_handler()
        try:
            await self.client.catch_up()
        except Exception as e:
            log.info("catch_up skipped (%s); gap scan will cover missed messages", e)
        if self.cfg["batch_processing"]["gap_scan_on_start"]:
            for ch in self.channels.values():
                if ch["enabled"] and ch.get("monitor_new", True):
                    try:
                        await self.gap_scan(ch)
                    except Exception as e:
                        log.warning("Startup gap scan failed for %s: %s", ch["source_channel"], e)
        log.info("Running: %d channel(s), speed profile %s", len(self.channels), self.api.profile_name)
        try:
            await self.worker_loop()
        finally:
            self.request_stop(user=False)
            self.store.recover_abandoned(force=True)
            if not self.user_stop:
                self.stopping = False
                self._stop.clear()


# ==============================================================================
# 8. LOCKING, ENV, CLI & ENTRYPOINT
# ==============================================================================

def setup_logging():
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s - %(levelname)s - %(message)s",
        handlers=[logging.StreamHandler(sys.stdout)],
    )
    logging.getLogger("telethon").setLevel(logging.WARNING)


def acquire_lock():
    try:
        fd = open(LOCK_FILE, "a+")
        try:
            if os.name == "nt":
                import msvcrt
                msvcrt.locking(fd.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except (IOError, OSError):
            log.error("Another instance is already running. Stop it first.")
            fd.close()
            return None
        fd.seek(0)
        fd.truncate()
        fd.write(str(os.getpid()))
        fd.flush()
        return fd
    except Exception as e:
        log.warning("Could not create lock file (%s); continuing without lock", e)
        return True


def release_lock(fd):
    if fd and fd is not True:
        try:
            fd.close()
        except Exception:
            pass
        try:
            os.remove(LOCK_FILE)
        except Exception:
            pass


def load_env(path: str = ".env"):
    p = Path(path)
    if p.exists():
        for line in p.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line and not line.startswith("#") and "=" in line:
                k, v = line.split("=", 1)
                os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


def get_credentials():
    load_env()
    try:
        return int(os.environ["TG_API_ID"]), os.environ["TG_API_HASH"], os.environ.get("TG_PHONE")
    except KeyError as e:
        log.error("Missing environment variable %s (set TG_API_ID, TG_API_HASH, TG_PHONE or use .env)", e)
        return None


def cli_status(store: JobStore):
    print(json.dumps({
        "totals": store.stats(),
        "methods": store.method_counts(),
        "timing": store.timing(),
    }, indent=2))


def cli_explain(store: JobStore, job_id: int):
    e = store.explain(job_id)
    if not e["job"]:
        print(f"No job {job_id}")
        return
    j = e["job"]
    print(
        f"Job {job_id}: source {j['source_channel']}/{j['source_message_id']} op={j['operation']} "
        f"status={j['status']} attempts={j['attempts']} method={j['last_method']}\n"
        f"  last_error: {j['last_error']}"
    )
    for d in e["deliveries"]:
        print(f"  delivered -> {d['destination_channel']}/{d['destination_message_id']} ({d['processing_mode']})")
    if e["bot_op"]:
        print(f"  bot_op: {e['bot_op']}")


async def dry_run(client, cfg: Dict):
    for ch in cfg["channels"]:
        if not ch["enabled"]:
            continue
        s, e = ch["start_message_id"] or 0, ch["end_message_id"] or 0
        if s == 0 and e == 0:
            print(f"{ch['source_channel']}: range 0-0 (whole-channel guard active: live monitor only)")
            continue
        kw = {"max_id": e + 1} if e else {}
        entity = await client.get_entity(ch["source_channel"])
        msgs = [
            m async for m in client.iter_messages(entity, min_id=max(s - 1, 0), reverse=True, limit=5, **kw)
        ]
        print(f"{ch['source_channel']}: range {s}-{e or 'end'} -> first ids {[m.id for m in msgs]}")


async def amain(args) -> int:
    cfg = load_config(args.config)
    if not cfg:
        return 2
    store = JobStore(cfg["paths"]["jobs_db"], cfg["jobs"]["lease_seconds"], cfg["jobs"]["max_attempts"])
    try:
        if args.status:
            cli_status(store)
            return 0
        if args.explain is not None:
            cli_explain(store, args.explain)
            return 0
        if args.list_failed:
            for r in store.list_jobs((FAILED_PERMANENT, NEEDS_MANUAL_REVIEW, AMBIGUOUS), 500):
                print(r)
            return 0
        if args.requeue_failed:
            print("requeued:", store.requeue_all((FAILED_PERMANENT, NEEDS_MANUAL_REVIEW)))
            return 0

        creds = get_credentials()
        if not creds:
            return 2
        api_id, api_hash, phone = creds
        lock = None if args.make_session_string else acquire_lock()
        if lock is None and not args.make_session_string:
            return 1

        from telethon import TelegramClient
        from telethon.errors import AuthKeyError, SessionExpiredError, UserDeactivatedError
        from telethon.sessions import SQLiteSession, StringSession

        if args.make_session_string:
            async with TelegramClient(StringSession(), api_id, api_hash) as tmp:
                await tmp.start(phone=phone)
                print("\nTG_SESSION_STRING (keep SECRET - full login to your account):\n")
                print(tmp.session.save())
            return 0

        env_session = os.environ.get("TG_SESSION_STRING", "").strip()
        if env_session:
            try:
                session = StringSession("".join(env_session.split()))
            except ValueError:
                log.error("TG_SESSION_STRING is invalid. Re-copy the full string from --make-session-string.")
                return 3
            log.info("Using session from TG_SESSION_STRING")
        else:
            sdir = Path(cfg["paths"]["session_dir"])
            sdir.mkdir(parents=True, exist_ok=True)
            session = SQLiteSession(str(sdir / "forwarder"))
            try:
                session._conn.execute("PRAGMA journal_mode=WAL;")
            except Exception:
                pass

        client = TelegramClient(
            session, api_id, api_hash,
            connection_retries=-1, retry_delay=2, request_retries=5, auto_reconnect=True,
        )
        client.flood_sleep_threshold = 0
        app = None
        try:
            if env_session:
                await client.connect()
                if not await client.is_user_authorized():
                    log.error("TG_SESSION_STRING is invalid or expired.")
                    return 3
            else:
                await client.start(phone=phone)
            log.info("Telegram client started")

            if args.dry_run:
                await dry_run(client, cfg)
                return 0

            app = App(client, cfg, store)
            loop = asyncio.get_running_loop()
            for sig in (signal.SIGINT, signal.SIGTERM):
                try:
                    loop.add_signal_handler(sig, lambda: app.request_stop(True))
                except NotImplementedError:
                    pass

            failures = 0
            while not app.user_stop:
                started = time.time()
                try:
                    if not client.is_connected():
                        await client.connect()
                        if not await client.is_user_authorized():
                            log.error("Session no longer authorised")
                            return 3
                    await app.run()
                    if app.user_stop:
                        break
                except (AuthKeyError, SessionExpiredError, UserDeactivatedError) as e:
                    log.error("Fatal session error: %s", e)
                    return 3
                except Exception as e:
                    failures = 1 if time.time() - started > 600 else failures + 1
                    wait = min(30 * failures, 300)
                    log.error("Run failed (%s). Supervisor restarting in %ss.", e, wait, exc_info=True)
                    await asyncio.sleep(wait)
            return 0
        finally:
            try:
                await client.disconnect()
            except Exception:
                pass
            release_lock(lock)
            log.info("Stopped")
    finally:
        store.close()


def main():
    ap = argparse.ArgumentParser(description="Telegram Channel Forwarder (single-file production edition)")
    ap.add_argument("--config", default="config.json")
    ap.add_argument("--status", action="store_true", help="print job statistics and exit")
    ap.add_argument("--explain", type=int, metavar="JOB_ID", help="explain what happened to a job")
    ap.add_argument("--list-failed", action="store_true")
    ap.add_argument("--requeue-failed", action="store_true", help="requeue FAILED_PERMANENT/NEEDS_MANUAL_REVIEW jobs")
    ap.add_argument("--dry-run", action="store_true", help="scan ranges only; send nothing")
    ap.add_argument("--make-session-string", action="store_true", help="log in once and print TG_SESSION_STRING")
    args = ap.parse_args()
    args.config = os.path.abspath(args.config)
    data_dir = os.environ.get("DATA_DIR", "").strip()
    if data_dir:
        os.makedirs(data_dir, exist_ok=True)
        os.chdir(data_dir)
    setup_logging()
    try:
        sys.exit(asyncio.run(amain(args)) or 0)
    except KeyboardInterrupt:
        log.info("Interrupted")


if __name__ == "__main__":
    main()
