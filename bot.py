#!/usr/bin/env python3
"""Flat hunter: ищет квартиры в аренду на Otodom, фильтрует и публикует в Telegram-группу.

Запуск:
  python3 bot.py              — обычный прогон (поиск + проверка статусов + публикация)
  python3 bot.py --dry-run    — показать, что было бы опубликовано, ничего не отправляя
  python3 bot.py --chat-id    — показать id чатов, куда добавлен бот (для TELEGRAM_CHAT_ID)

Переменные окружения (или файл .env рядом): TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID.
Только стандартная библиотека Python 3.11+.
"""
from __future__ import annotations

import argparse
import calendar
import html
import json
import os
import re
import sys
import time
import tomllib
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import uuid
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from zoneinfo import ZoneInfo

ROOT = Path(__file__).resolve().parent
STATE_PATH = ROOT / "state.json"
TZ = ZoneInfo("Europe/Warsaw")
UA = ("Mozilla/5.0 (Macintosh; Intel Mac OS X 14_0) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/131.0 Safari/537.36")
OTODOM = "https://www.otodom.pl"
ROOM_WORDS = {1: "ONE", 2: "TWO", 3: "THREE", 4: "FOUR", 5: "FIVE", 6: "SIX",
              7: "SEVEN", 8: "EIGHT", 9: "NINE", 10: "TEN", 11: "MORE"}
WORD_ROOMS = {v: k for k, v in ROOM_WORDS.items()}


def log(*a):
    print(datetime.now(TZ).strftime("%H:%M:%S"), *a, flush=True)


# ---------------------------------------------------------------- HTTP

def http_get(url: str, retries: int = 3) -> tuple[int, bytes]:
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Language": "pl-PL,pl;q=0.9"})
    for attempt in range(retries):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            if e.code in (404, 410):
                return e.code, b""
            if e.code in (429, 500, 502, 503, 504) and attempt < retries - 1:
                time.sleep(5 * (attempt + 1))
                continue
            return e.code, b""
        except (urllib.error.URLError, TimeoutError) as e:
            if attempt < retries - 1:
                time.sleep(5 * (attempt + 1))
                continue
            log("network error", url, e)
            return 0, b""
    return 0, b""


def next_data(body: bytes) -> dict | None:
    m = re.search(rb'<script id="__NEXT_DATA__"[^>]*>(.*?)</script>', body, re.S)
    if not m:
        return None
    try:
        return json.loads(m.group(1))
    except json.JSONDecodeError:
        return None


# ---------------------------------------------------------------- text analysis

def norm(text: str) -> str:
    text = text.lower().replace("ł", "l")
    text = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in text if not unicodedata.combining(ch))


def strip_html(s: str) -> str:
    s = re.sub(r"<br\s*/?>|</p>|</li>", "\n", s or "", flags=re.I)
    s = re.sub(r"<[^>]+>", " ", s)
    return html.unescape(re.sub(r"[ \t]+", " ", s)).strip()


PET = r"(?:zwierz\w*|pupil\w*|psem|psa\b|psy\b|psami|pies\b|kot\w*|pet\w*)"
PETS_NEG = [
    r"bez\s+(?:zwierz|pupil|psow|psa\b|kotow|kota\b)",
    rf"\bnie\b[^.,;\n!]{{0,40}}?{PET}",
    r"zwierz\w*\s*(?:[:\-–]\s*)?(?:sa\s+)?nie\b(?!\s+ma\b)(?!\s+jest\s+problem)",
    r"zwierz\w*[^.,;\n]{0,15}\bnie\s+(?:sa\s+)?(?:akcept|dozwol|mile|przyjm|wchodz|wolno|moz)",
    r"zakaz\w*[^.,;\n]{0,20}zwierz",
    r"\bno\s+pets\b",
    r"(?:zadnych|zadne)\s+zwierz",
]
PETS_POS = [
    rf"{PET}[^.;\n]{{0,30}}(?:mile\s+widz|akceptow|dozwolon|mozliw|\bok\b|\btak\b|przyjmuj|zaakceptuj|wita|welcome|allowed|friendly)",
    r"przyjazn\w*\s+(?:dla\s+)?zwierz",
    r"pet[\s-]?friendly",
    r"akceptuj\w*\s+(?:\w+\s+){0,2}zwierz",
    r"(?:mozna|mozliwosc|mozliwe)\s+(?:\w+\s+){0,2}ze?\s+zwierz",
    r"(?:dla\s+osob|dla\s+najemc\w*)\s+ze?\s+zwierz",
    r"(?:lokator|najemc)\w*\s+ze?\s+zwierz",
    r"zgod\w*\s+na\s+(?:\w+\s+){0,2}zwierz",
    r"otwar\w*\s+na\s+(?:\w+\s+){0,2}ze?\s*zwierz",
]
PETS_MAYBE = rf"{PET}[^.;\n]{{0,40}}(?:do\s+uzgodnienia|po\s+uzgodnieniu|do\s+negocjacji|do\s+ustalenia|indywidualnie|po\s+rozmowie)"


def detect_pets(text: str) -> str:
    """'yes' | 'no' | 'maybe' | 'unknown'"""
    t = norm(text)
    # «nie ma problemu ze zwierzętami» и подобное — это «можно»
    t = re.sub(r"\bnie\s+(?:ma\s+problemu|stanowi\w*\s+problemu|przeszkadza\w*|wyklucza\w*|boimy\s+sie)",
               " zwierzeta ok ", t)
    if re.search(PETS_MAYBE, t):
        return "maybe"
    if any(re.search(p, t) for p in PETS_NEG):
        return "no"
    if any(re.search(p, t) for p in PETS_POS):
        return "yes"
    return "unknown"


CONDITION_RULES = [
    ("⚠️ Требует ремонта", r"do\s+(?:odswiezenia|remontu)|wymaga\w*\s+(?:\w+\s+)?(?:remontu|odswiezenia)"),
    ("Новостройка / первый наём", r"nowe\s+budownictwo|nowy\w*\s+(?:budyn|blok|inwestycj)|nowej\s+inwestycj|pierwszy\s+najem|pierwszym\s+najemc|pierwszego\s+najemc|nigdy\s+nie\s+zamieszk"),
    ("После ремонта", r"po\s+(?:\w+\s+)?remoncie|swiezo\s+(?:wy)?remont|swiezo\s+odnowion|odnowion\w*|wyremontowan\w*|odswiezon\w*|nowo\s+wykonczon"),
    ("Высокий стандарт", r"wysoki\w*\s+standard|wysokim\s+standardzie|luksus|premium"),
]


def detect_condition(text: str) -> str | None:
    t = norm(text)
    for label, rx in CONDITION_RULES:
        if re.search(rx, t):
            return label
    return None


def detect_furnished(text: str, equipment: list[str]) -> str | None:
    t = norm(text)
    if re.search(r"nieumeblowan|bez\s+mebli|bez\s+umeblowania|puste\s+mieszkanie", t):
        return "no"
    if "furniture" in equipment or re.search(r"umeblowan|w\s+pelni\s+wyposazon|meble\s+(?:w\s+cenie|zostaj)", t):
        return "yes"
    return None


MONTHS = ["stycz", "lut", "mar", "kwie", "maj", "czerw", "lip", "sierp", "wrze", "pazdz", "listop", "grud"]


def _month_date(month: int, day: int, today: date, year: int | None = None) -> date | None:
    if year is None:
        year = today.year if month >= today.month else today.year + 1
    elif year < 100:
        year += 2000
    day = min(max(day, 1), calendar.monthrange(year, month)[1])
    try:
        return date(year, month, day)
    except ValueError:
        return None


def detect_move_in(text: str, today: date) -> date | None:
    t = norm(text)
    if re.search(r"od\s+(?:zaraz|teraz|dzis|reki|razu)|od\s+zaraz|natychmiast|dostepne\s+od\s+zaraz|wolne\s+od\s+zaraz", t):
        return today
    m = re.search(r"(?:od|dostepn\w*|wolne)\s+(?:od\s+)?(\d{1,2})[./-](\d{1,2})(?:[./-](\d{2,4}))?", t)
    if m and 1 <= int(m.group(2)) <= 12:
        return _month_date(int(m.group(2)), int(m.group(1)), today, int(m.group(3)) if m.group(3) else None)
    m = re.search(r"\bod\s+(?:(\d{1,2})\s+)?(" + "|".join(MONTHS) + r")\w*", t)
    if m:
        month = next(i for i, p in enumerate(MONTHS, 1) if m.group(2).startswith(p))
        return _month_date(month, int(m.group(1) or 1), today)
    if re.search(r"od\s+nowego\s+roku", t):
        return date(today.year + 1, 1, 1)
    return None


# ---------------------------------------------------------------- costs & assessment

AMT = r"(\d{1,3}(?:[  .,]\d{3})+(?:[.,]\d{1,2})?|\d+(?:[.,]\d{1,2})?)\s*(?:zl|pln|zlotych)\b"


def parse_amount(s: str) -> int | None:
    s = re.sub(r"[  ]", "", s)
    if re.search(r"[.,]\d{1,2}$", s):
        s = re.sub(r"[.,]\d{1,2}$", "", s)
    s = s.replace(".", "").replace(",", "")
    return int(s) if s.isdigit() else None


UTILITIES = [("свет", r"prad\w*|energi\w*\s+elektryczn\w*|elektryczno\w*"), ("газ", r"\bgaz\w*"),
             ("вода", r"\bwod[aey]\b|\bwode\b"), ("отопление", r"ogrzewani\w*"), ("интернет", r"internet\w*")]


def extract_costs(text: str) -> dict:
    """Доп. платежи из текста: media, парковка, по счётчику, залог, комиссия агентства."""
    t = norm(text)
    out: dict = {}
    for s in re.split(r"\n|;|(?<=[a-z0-9)])\.\s", t):
        m = re.search(AMT, s)
        amt = parse_amount(m.group(1)) if m else None
        if re.search(r"\bmedia\b|oplaty\s+licznikow|utilities|rachunki", s) and not re.search(r"administrac|wspolnot", s):
            if amt and 30 <= amt <= 1500 and "media" not in out:
                out["media"] = amt
        if re.search(r"miejsc\w*\s+(?:postojow|parkingow|garazow|w\s+garazu|w\s+hali)|parking|garaz\w*|hal\w*\s+garazow", s):
            if re.search(r"w\s+cenie|wliczon|gratis|bezplatn|included|w\s+ramach\s+czynszu", s):
                out.setdefault("parking", "included")
            elif amt and 50 <= amt <= 900:
                out.setdefault("parking", amt)
                if re.search(r"opcjonaln|optional|mozliwo|mozna|na\s+zyczenie|do\s+wynajeci|do\s+wynajmu|dodatkowo\s+wynaj", s):
                    out["parking_optional"] = True
        if re.search(r"kaucj|deposit", s) and amt and amt >= 500 and "deposit" not in out:
            out["deposit"] = amt
    metered = []
    for name, rx in UTILITIES:
        if re.search(rf"(?:{rx})[^.\n]{{0,60}}(?:zuzyci|licznik|dodatkow|osobn|platn|we\s+wlasnym|rachunk|faktur)", t) or \
           re.search(rf"(?:dodatkowo|osobno|\bplus\b|\+|oraz\s+oplat\w*\s+za)[^.\n]{{0,40}}(?:{rx})", t):
            metered.append(name)
    if metered:
        out["metered"] = metered
    if re.search(r"bez\s+(?:\w+\s+)?prowizj|0\s*%\s*prowizj|prowizj\w*\s*(?:[:\-]\s*)?(?:0\s*%|0\s*zl|brak)|nie\s+pobieramy\s+(?:\w+\s+)?prowizj|no\s+(?:agency\s+)?(?:fee|commission)", t):
        out["commission"] = "none"
    elif m := re.search(r"prowizj\w*[^.\n]{0,50}?(\d{1,3})\s*%|(\d{1,3})\s*%\s*(?:\w+\s+){0,2}(?:prowizj|wynagrodz)", t):
        out["commission"] = f"{m.group(1) or m.group(2)}%"
    elif m := re.search(r"prowizj\w*[^.\n]{0,40}?" + AMT, t):
        out["commission"] = f"{fmt_pln(parse_amount(m.group(1)))} zł"
    elif re.search(r"prowizj|wynagrodzeni\w*\s+(?:dla\s+)?(?:agencj|posrednik|biur)|commission|agency\s+fee", t):
        out["commission"] = "yes"
    return out


def detect_features(text: str, equipment: list[str]) -> dict:
    t = norm(text)
    return {
        "metro": bool(re.search(r"\bmetr(?:o|a|em|ze)\b(?!\s+kwadrat)", t)),
        "aircon": bool(re.search(r"klimatyzac|klimatyzowan|air\s*condition", t)) or "air_conditioning" in equipment,
        "lift": "lift" in equipment or bool(re.search(r"\bwind(?:a|y|e|zie)\b", t)),
    }


def compute_market(listing: dict) -> dict:
    """Медианная цена (аренда + czynsz) за м² по районам — для оценки «дешевле/дороже района»."""
    by: dict[str, list[float]] = {}
    for ad in listing.values():
        b, area = base_cost(ad), ad.get("area")
        if b and area and area > 15:
            by.setdefault(ad.get("district") or "_", []).append(b / area)
            by.setdefault("_all", []).append(b / area)
    med = lambda xs: sorted(xs)[len(xs) // 2]
    return {d: round(med(v), 1) for d, v in by.items() if len(v) >= 8}


def assess(ad: dict, market: dict | None, today: date) -> tuple[list[str], list[str], str]:
    pros: list[tuple[int, str]] = []
    cons: list[tuple[int, str]] = []
    market = market or {}
    ref = market.get(ad.get("district") or "") or market.get("_all")
    b = base_cost(ad)
    if ref and b and ad.get("area"):
        delta = round((b / ad["area"] / ref - 1) * 100)
        if delta <= -8:
            pros.append((2, f"на {-delta}% дешевле района за м²"))
        elif delta >= 10:
            cons.append((2, f"на {delta}% дороже района за м²"))
    ff = ad.get("free_from")
    if ff and date.fromisoformat(ff) <= today + timedelta(days=7):
        pros.append((1, "можно заехать сразу"))
    pets = ad.get("pets")
    if pets == "yes":
        pros.append((2, "с животными можно"))
    elif pets == "maybe":
        cons.append((1, "животные — нужно согласие владельца"))
    else:
        cons.append((1, "про животных не сказано — уточнить"))
    c = ad.get("costs") or {}
    if ad.get("private"):
        pros.append((1, "собственник, без комиссии"))
    elif c.get("commission") == "none":
        pros.append((1, "агентство без комиссии"))
    else:
        cons.append((2 if c.get("commission") not in (None, "yes") else 1, "комиссия агентства"))
    if ad.get("czynsz") is None:
        cons.append((1, "czynsz не указан"))
    if ad.get("deposit") and ad.get("price") and ad["deposit"] >= 1.9 * ad["price"]:
        cons.append((1, "залог за 2 месяца"))
    by = ad.get("build_year")
    cond = ad.get("condition") or ""
    if cond.startswith("⚠️"):
        cons.append((2, "требует ремонта"))
    elif (by and by >= 2015) or cond.startswith("Новостройка"):
        pros.append((1, "новый дом"))
    elif cond in ("После ремонта", "Высокий стандарт"):
        pros.append((1, ""))  # уже видно в строке «🏠», только добавляем балл
    elif by and by < 1970:
        cons.append((1, f"старый дом ({by})"))
    if ad.get("metro"):
        pros.append((1, "рядом метро"))
    if ad.get("balcony"):
        pros.append((1, "балкон"))
    if ad.get("aircon"):
        pros.append((1, "кондиционер"))
    fl = str(ad.get("floor") or "")
    if fl.startswith("партер"):
        cons.append((1, "первый этаж"))
    m = re.match(r"(\d+)", fl)
    if m and int(m.group(1)) >= 4 and not ad.get("lift"):
        cons.append((1, "высоко без лифта"))
    rooms, area = ad.get("rooms") or 0, ad.get("area") or 0
    if rooms and area and area / rooms < 17:
        cons.append((1, "тесновато для такого числа комнат"))
    score = sum(w for w, _ in pros) - sum(w for w, _ in cons)
    verdict = "✅ Стоит посмотреть" if score >= 3 else "🤔 Можно рассмотреть" if score >= 0 else "⚠️ Скорее нет"
    order = lambda xs: [t for _, t in sorted(xs, key=lambda x: -x[0]) if t]
    return order(pros), order(cons), verdict


# ---------------------------------------------------------------- Otodom

def search_url(cfg: dict, page: int) -> str:
    s = cfg["search"]
    rooms = ",".join(ROOM_WORDS[r] for r in s["rooms"])
    q = {"priceMax": s["max_total_pln"], "roomsNumber": f"[{rooms}]",
         "by": "LATEST", "direction": "DESC", "limit": 72, "page": page}
    if s.get("min_area_m2"):
        q["areaMin"] = s["min_area_m2"]
    return f"{OTODOM}/pl/wyniki/wynajem/mieszkanie/{s['location']}?" + urllib.parse.urlencode(q)


def parse_search_item(it: dict) -> dict:
    locs = (it.get("location") or {}).get("reverseGeocoding", {}).get("locations", []) or []
    district = next((l["name"] for l in locs if l.get("locationLevel") == "district"), None)
    sub = next((l["name"] for l in locs if l.get("locationLevel") in ("residential", "neighbourhood")), None)
    street = (((it.get("location") or {}).get("address") or {}).get("street") or {}).get("name")
    return {
        "id": str(it["id"]),
        "slug": it["slug"],
        "url": f"{OTODOM}/pl/oferta/{it['slug']}",
        "title": it.get("title") or "",
        "rooms": WORD_ROOMS.get(it.get("roomsNumber") or "", None),
        "area": it.get("areaInSquareMeters"),
        "price": (it.get("totalPrice") or {}).get("value"),
        "czynsz": (it.get("rentPrice") or {}).get("value"),
        "district": district,
        "subdistrict": sub if sub != district else None,
        "street": street,
        "private": bool(it.get("isPrivateOwner")),
        "created": it.get("createdAtFirst") or it.get("dateCreated"),
        "promoted": bool(it.get("isPromoted")),
        "images": [i["url"] for i in it.get("images") or [] if i.get("url")],
    }


FLOORS = {"ground_floor": "партер", "cellar": "подвал", "garret": "мансарда", "floor_higher_10": ">10"}


def fetch_detail(ad: dict, today: date) -> dict | None:
    """Возвращает обновлённую карточку; status='removed' если снято; None при сетевой ошибке."""
    code, body = http_get(ad["url"])
    if code in (404, 410):
        return {**ad, "status": "removed", "http": code}
    if code != 200:
        return None
    nd = next_data(body)
    a = ((nd or {}).get("props", {}).get("pageProps", {}) or {}).get("ad")
    if not a:
        return {**ad, "status": "removed", "http": 404}
    ch = {c["key"]: c.get("value") for c in a.get("characteristics") or []}
    info = {i["label"]: [v.split("::")[-1] for v in i.get("values") or []]
            for i in (a.get("additionalInformation") or []) + (a.get("topInformation") or [])}
    desc = strip_html(a.get("description") or "")
    text = f"{a.get('title', '')}\n{desc}"

    def num(k):
        try:
            return int(float(ch[k]))
        except (KeyError, TypeError, ValueError):
            return None

    free_from = None
    if ch.get("free_from"):
        try:
            free_from = date.fromisoformat(ch["free_from"][:10])
        except ValueError:
            pass
    if free_from is None:
        free_from = detect_move_in(desc, today)
    floor_raw = ch.get("floor_no") or ""
    floor = FLOORS.get(floor_raw) or (floor_raw.replace("floor_", "") if floor_raw.startswith("floor_") else None)
    total_floors = num("building_floors_num")
    equipment = info.get("equipment_types", []) + info.get("extras_types", [])
    locs = ((a.get("location") or {}).get("reverseGeocoding") or {}).get("locations") or []
    district = next((l["name"] for l in locs if l.get("locationLevel") == "district"), None)
    imgs = [i.get("large") or i.get("url") for i in a.get("images") or []]
    costs = extract_costs(desc)
    return {
        **ad,
        "title": a.get("title") or ad.get("title"),
        "status": "active" if (a.get("status") or "active") == "active" else "removed",
        "price": num("price") or ad.get("price"),
        "czynsz": num("rent") if "rent" in ch else ad.get("czynsz"),
        "deposit": num("deposit") or costs.get("deposit"),
        "costs": costs,
        **detect_features(text, equipment),
        "area": num("m") or ad.get("area"),
        "rooms": num("rooms_num") or ad.get("rooms"),
        "district": ad.get("district") or district,
        "free_from": free_from.isoformat() if free_from else None,
        "pets": detect_pets(text),
        "condition": detect_condition(text),
        "furnished": detect_furnished(text, equipment),
        "build_year": num("build_year"),
        "floor": f"{floor}/{total_floors}" if floor and total_floors else floor,
        "balcony": any(x in equipment for x in ("balcony", "terrace", "garden")),
        "images": [u for u in imgs if u] or ad.get("images", []),
    }


def dedup_keys(ad: dict) -> set[str]:
    """Одна и та же квартира, перевыложенная под новым id или другим агентством:
    совпадает название, либо район + комнаты + площадь + цена."""
    title = re.sub(r"\W+", "", norm(ad.get("title") or ""))[:40]
    return {f"t|{ad.get('district')}|{base_cost(ad)}|{title}",
            f"p|{ad.get('district')}|{ad.get('rooms')}|{round(ad.get('area') or 0)}|{base_cost(ad)}"}


def base_cost(ad: dict) -> int | None:
    """Аренда + czynsz — то, что видно в выдаче."""
    if ad.get("price") is None:
        return None
    return ad["price"] + (ad.get("czynsz") or 0)


def total_cost(ad: dict) -> int | None:
    """Аренда + czynsz + media (если сумма указана). Парковка по желанию и счётчики не входят."""
    b = base_cost(ad)
    if b is None:
        return None
    c = ad.get("costs") or {}
    extra = c.get("media") or 0
    if isinstance(c.get("parking"), int) and not c.get("parking_optional"):
        extra += c["parking"]
    return b + extra


def move_in_limit(cfg: dict, today: date) -> date | None:
    n = cfg["search"].get("max_move_in_months_ahead", -1)
    if n is None or n < 0:
        return None
    y, m = today.year, today.month + n
    y, m = y + (m - 1) // 12, (m - 1) % 12 + 1
    return date(y, m, calendar.monthrange(y, m)[1])


def quick_reject(ad: dict, cfg: dict) -> str | None:
    s = cfg["search"]
    if ad.get("rooms") not in s["rooms"]:
        return "rooms"
    tc = base_cost(ad)
    if tc is None or tc > s["max_total_pln"]:
        return "budget"
    if s.get("min_area_m2") and (ad.get("area") or 0) < s["min_area_m2"]:
        return "area"
    d = (ad.get("district") or "").lower()
    if s.get("districts") and d not in {x.lower() for x in s["districts"]}:
        return "district"
    if d and d in {x.lower() for x in s.get("exclude_districts", [])}:
        return "district"
    if s.get("private_only") and not ad.get("private"):
        return "agency"
    return None


def full_reject(ad: dict, cfg: dict, today: date) -> str | None:
    s = cfg["search"]
    if ad.get("status") != "active":
        return "inactive"
    r = quick_reject(ad, cfg)
    if r:
        return r
    if (total_cost(ad) or 0) > s["max_total_pln"]:
        return "budget-total"
    if s.get("require_czynsz_known") and ad.get("czynsz") is None:
        return "czynsz-unknown"
    cond = ad.get("condition") or ""
    if cond.startswith("⚠️"):
        return "needs-renovation"
    min_year = s.get("min_build_year") or 0
    if min_year:
        by = ad.get("build_year")
        if by and by < min_year:
            return "old-building"
        good = cond.startswith("Новостройка") or cond == "Высокий стандарт"
        if not by and s.get("require_good_standard", True) and not good:
            return "year-unknown"
    mode = s.get("pets", "allowed_or_unknown")
    if mode == "allowed" and ad.get("pets") not in ("yes", "maybe"):
        return "pets"
    if mode == "allowed_or_unknown" and ad.get("pets") == "no":
        return "pets"
    lim = move_in_limit(cfg, today)
    if lim and ad.get("free_from") and date.fromisoformat(ad["free_from"]) > lim:
        return "move-in"
    return None


# ---------------------------------------------------------------- card

def fmt_pln(v) -> str:
    return f"{v:,}".replace(",", " ") if isinstance(v, int) else "?"


def fmt_date(iso: str | None, today: date) -> str:
    if not iso:
        return "не указано"
    d = date.fromisoformat(iso)
    return "сразу" if d <= today else d.strftime("%d.%m.%Y")


PETS_LABEL = {"yes": "✅ можно", "maybe": "🤝 по согласованию с владельцем", "no": "⛔ нельзя",
              "unknown": "❔ в объявлении не указано"}


def visible_len(h: str) -> int:
    return len(html.unescape(re.sub(r"<[^>]+>", "", h)))


def build_caption(ad: dict, cfg: dict, today: date, market: dict | None = None) -> str:
    e = html.escape
    c = ad.get("costs") or {}
    star = "⭐ " if ad.get("rooms") == cfg["search"].get("preferred_rooms") else ""
    place = ", ".join(x for x in (ad.get("district"), ad.get("subdistrict")) if x) or "Warszawa"
    head = [f"{star}<b>{ad.get('rooms', '?')} комн. · {ad.get('area', '?')} м² · {e(place)}</b>"]
    if ad.get("status") == "active":
        status = "🟢 Доступна"
    else:
        status = "🔴 <b>Снята с публикации</b>" + (f" {ad['removed_at']}" if ad.get("removed_at") else "")
    loc = f"📍 {e(ad['street'])} · " if ad.get("street") else ""
    head.append(f'{status} · {loc}<a href="{e(ad["url"])}">Otodom</a>')

    # 1. Стоимость
    parts = [f"аренда {fmt_pln(ad.get('price'))}",
             f"czynsz {fmt_pln(ad['czynsz'])}" if ad.get("czynsz") is not None else "czynsz не указан"]
    if c.get("media"):
        parts.append(f"media ~{fmt_pln(c['media'])}")
    money = ["💰 " + " + ".join(parts)]
    if c.get("parking") == "included":
        money.append("🅿️ парковка входит в цену")
    elif isinstance(c.get("parking"), int):
        money.append(f"🅿️ парковка +{fmt_pln(c['parking'])}" + (" (по желанию)" if c.get("parking_optional") else ""))
    if c.get("metered"):
        money.append("⚡ отдельно по счётчику: " + ", ".join(c["metered"]))
    dep = f"залог {fmt_pln(ad['deposit'])}" if ad.get("deposit") else "залог не указан"
    money.append(f"<b>Итого ≈ {fmt_pln(total_cost(ad))} zł/мес</b> · {dep}")
    if ad.get("old_total") and ad["old_total"] != total_cost(ad):
        money.append(f"💸 раньше было {fmt_pln(ad['old_total'])} zł")

    # 2–4. Дата, животные, кто сдаёт
    if ad.get("private"):
        who = "👤 Собственник · без комиссии"
    else:
        com = c.get("commission")
        who = "🏢 Агентство · " + {None: "комиссия не указана", "none": "без комиссии",
                                   "yes": "есть комиссия (размер не указан)"}.get(com, f"комиссия {com}")
    facts = [f"📅 Свободна: {fmt_date(ad.get('free_from'), today)}",
             f"🐾 Животные: {PETS_LABEL.get(ad.get('pets'), PETS_LABEL['unknown'])}",
             who]

    # 5. Коротко о квартире и рекомендация
    about = []
    if ad.get("condition"):
        about.append(ad["condition"])
    if ad.get("build_year"):
        about.append(f"дом {ad['build_year']}")
    if ad.get("floor"):
        about.append(f"{ad['floor']} эт.")
    if ad.get("lift"):
        about.append("лифт")
    if ad.get("furnished") == "yes":
        about.append("с мебелью")
    elif ad.get("furnished") == "no":
        about.append("без мебели")
    pros, cons, verdict = assess(ad, market, today)

    def render(np: int, nc: int) -> str:
        tail = []
        if about:
            tail.append("🏠 " + " · ".join(about))
        if pros[:np]:
            tail.append("👍 " + ", ".join(pros[:np]))
        if cons[:nc]:
            tail.append("👎 " + ", ".join(cons[:nc]))
        tail.append(f"<b>{verdict}</b>")
        return "\n\n".join(["\n".join(head), "\n".join(money), "\n".join(facts), "\n".join(tail)])

    np, nc = len(pros), len(cons)
    text = render(np, nc)
    while visible_len(text) > 1024 and (np > 2 or nc > 2):
        np, nc = max(2, np - 1), max(2, nc - 1)
        text = render(np, nc)
    return text


# ---------------------------------------------------------------- Telegram

class Telegram:
    def __init__(self, token: str, chat_id: str):
        self.base = f"https://api.telegram.org/bot{token}/"
        self.chat_id = chat_id

    def call(self, method: str, params: dict | None = None, files: dict | None = None) -> dict:
        for _ in range(5):
            if files:
                body, ctype = multipart(params or {}, files)
            else:
                body, ctype = json.dumps(params or {}).encode(), "application/json"
            req = urllib.request.Request(self.base + method, data=body, headers={"Content-Type": ctype})
            try:
                with urllib.request.urlopen(req, timeout=60) as r:
                    return json.loads(r.read())
            except urllib.error.HTTPError as e:
                data = json.loads(e.read() or b"{}")
                retry = (data.get("parameters") or {}).get("retry_after")
                if e.code == 429 and retry:
                    log(f"telegram rate limit, жду {retry}s")
                    time.sleep(retry + 1)
                    continue
                return data
        return {"ok": False, "description": "too many retries"}

    def send_card(self, caption: str, photos: list[bytes]) -> tuple[int | None, bool]:
        """Возвращает (message_id с подписью, это_альбом)."""
        if len(photos) >= 2:
            media, files = [], {}
            for i, p in enumerate(photos[:10]):
                files[f"p{i}"] = (f"p{i}.jpg", p, "image/jpeg")
                m = {"type": "photo", "media": f"attach://p{i}"}
                if i == 0:
                    m.update(caption=caption, parse_mode="HTML")
                media.append(m)
            r = self.call("sendMediaGroup", {"chat_id": self.chat_id, "media": json.dumps(media)}, files)
            if r.get("ok"):
                return r["result"][0]["message_id"], True
            log("sendMediaGroup failed:", r.get("description"))
        if photos:
            r = self.call("sendPhoto", {"chat_id": self.chat_id, "caption": caption, "parse_mode": "HTML"},
                          {"photo": ("p.jpg", photos[0], "image/jpeg")})
            if r.get("ok"):
                return r["result"]["message_id"], True
            log("sendPhoto failed:", r.get("description"))
        r = self.call("sendMessage", {"chat_id": self.chat_id, "text": caption, "parse_mode": "HTML"})
        return (r["result"]["message_id"], False) if r.get("ok") else (None, False)

    def edit_card(self, msg_id: int, is_media: bool, caption: str) -> bool:
        if is_media:
            r = self.call("editMessageCaption", {"chat_id": self.chat_id, "message_id": msg_id,
                                                 "caption": caption, "parse_mode": "HTML"})
        else:
            r = self.call("editMessageText", {"chat_id": self.chat_id, "message_id": msg_id, "text": caption,
                                              "parse_mode": "HTML"})
        return r.get("ok") or "not modified" in (r.get("description") or "")

    def reply(self, msg_id: int, text: str):
        self.call("sendMessage", {"chat_id": self.chat_id, "text": text, "parse_mode": "HTML",
                                  "reply_parameters": {"message_id": msg_id, "allow_sending_without_reply": True}})


def multipart(fields: dict, files: dict) -> tuple[bytes, str]:
    boundary = uuid.uuid4().hex
    out = bytearray()
    for k, v in fields.items():
        out += f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode()
    for k, (fname, data, ctype) in files.items():
        out += (f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"; filename="{fname}"\r\n'
                f"Content-Type: {ctype}\r\n\r\n").encode() + data + b"\r\n"
    out += f"--{boundary}--\r\n".encode()
    return bytes(out), f"multipart/form-data; boundary={boundary}"


def download_photos(urls: list[str], limit: int) -> list[bytes]:
    out = []
    for u in urls[:limit]:
        base = u.split(";")[0]
        code, body = http_get(base + ";s=1280x960;q=80", retries=2)
        if code == 200 and body:
            out.append(body)
    return out


# ---------------------------------------------------------------- state

def load_state() -> dict:
    if STATE_PATH.exists():
        return json.loads(STATE_PATH.read_text())
    return {"ads": {}, "rejected": {}, "pending": {}}


def save_state(state: dict):
    tmp = STATE_PATH.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, ensure_ascii=False, indent=1, sort_keys=True))
    tmp.replace(STATE_PATH)


def load_env():
    f = ROOT / ".env"
    if f.exists():
        for line in f.read_text().splitlines():
            if "=" in line and not line.lstrip().startswith("#"):
                k, v = line.split("=", 1)
                os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


# ---------------------------------------------------------------- main flow

def fetch_listing(cfg: dict, stop_before: datetime | None = None) -> tuple[dict[str, dict], bool]:
    """Выдача по фильтру: {id: карточка из списка}, и пройдена ли она до конца.
    stop_before — быстрый режим: остановиться, когда пошли объявления старше этой даты."""
    r = cfg["run"]
    listing: dict[str, dict] = {}
    for page in range(1, r["max_pages"] + 1):
        code, body = http_get(search_url(cfg, page))
        nd = next_data(body) if code == 200 else None
        if not nd:
            log(f"страница поиска {page}: HTTP {code}, нет данных")
            return listing, False
        sa = nd["props"]["pageProps"]["data"]["searchAds"]
        fresh = 0
        for it in sa.get("items") or []:
            ad = parse_search_item(it)
            listing.setdefault(ad["id"], ad)
            if stop_before and not ad["promoted"] and parse_created(ad, stop_before - timedelta(days=1)) >= stop_before:
                fresh += 1
        if stop_before and fresh == 0:
            log(f"быстрый поиск: {page} стр., дальше только старые объявления")
            return listing, False
        total_pages = (sa.get("pagination") or {}).get("totalPages", 1)
        if page >= total_pages:
            log(f"выдача: {len(listing)} объявлений, {page} стр.")
            return listing, True
        time.sleep(r["request_delay_sec"])
    log(f"выдача: {len(listing)} объявлений (упёрлись в max_pages={r['max_pages']})")
    return listing, False


def parse_created(ad: dict, fallback: datetime) -> datetime:
    """Дата публикации. У части объявлений дата битая (напр. 1999-02-29) — тогда fallback."""
    try:
        return datetime.fromisoformat(ad["created"].replace("Z", "+00:00"))
    except (AttributeError, KeyError, ValueError):
        return fallback


def new_cutoff(cfg: dict, state: dict, now: datetime) -> datetime:
    if state.get("last_run"):
        return datetime.fromisoformat(state["last_run"]) - timedelta(hours=1)
    return now - timedelta(days=cfg["run"]["initial_days"])


def scan(cfg: dict, state: dict, listing: dict, now: datetime, today: date) -> list[dict]:
    """Новые объявления из выдачи → проверка по фильтрам → список прошедших (с деталями)."""
    cutoff = new_cutoff(cfg, state, now)
    known = set(state["ads"]) | set(state["rejected"]) | set(state["pending"])
    candidates = []
    for ad in listing.values():
        if ad["id"] in known or parse_created(ad, now) < cutoff:
            continue
        reason = quick_reject(ad, cfg)
        if reason:
            state["rejected"][ad["id"]] = [reason, now.isoformat()]
        else:
            candidates.append(ad)
    log(f"новых кандидатов: {len(candidates)}")

    passed = []
    for ad in candidates:
        time.sleep(cfg["run"]["request_delay_sec"])
        full = fetch_detail(ad, today)
        if full is None:
            continue  # сетевая ошибка — попробуем в следующий раз
        reason = full_reject(full, cfg, today)
        if reason:
            state["rejected"][ad["id"]] = [reason, now.isoformat()]
            log(f"  ✗ {ad['id']} {reason}: {ad['title'][:60]}")
        else:
            passed.append(full)
            log(f"  ✓ {ad['id']} {full['rooms']}к {total_cost(full)} zł {full.get('district')}: {ad['title'][:50]}")
    return passed


def check_statuses(cfg: dict, state: dict, tg: Telegram, listing: dict, complete: bool,
                   now: datetime, today: date) -> dict:
    """Есть в выдаче с той же ценой → активно, без запросов. Пропало или цена другая → открываем объявление."""
    stats = {"removed": 0, "changed": 0, "active": 0}
    horizon = now - timedelta(days=cfg["run"]["track_days"])
    stamp = now.strftime("%d.%m %H:%M")
    for ad_id, ad in list(state["ads"].items()):
        if ad.get("status") != "active" or datetime.fromisoformat(ad["posted_at"]) < horizon:
            continue
        seen = listing.get(ad_id)
        if seen and base_cost(seen) == base_cost(ad):
            ad["last_check"] = now.isoformat()
            ad["misses"] = 0
            stats["active"] += 1
            continue
        if not seen and not complete:
            stats["active"] += 1  # выдачу не дочитали — не можем судить
            continue
        time.sleep(cfg["run"]["request_delay_sec"])
        new = fetch_detail(ad, today)
        if new is None:
            stats["active"] += 1
            continue
        if new["status"] == "removed" and new.get("http") == 404 and ad.get("misses", 0) < 1:
            ad["misses"] = ad.get("misses", 0) + 1  # одна ошибка 404 может быть случайной — ждём подтверждения
            stats["active"] += 1
            continue
        new.pop("http", None)
        new["misses"] = 0
        old_total, new_total = total_cost(ad), total_cost(new)
        notes = []
        if new["status"] != "active":
            new["removed_at"] = stamp
            notes.append("🔴 <b>Снято с публикации</b> — скорее всего, уже сдана.")
            stats["removed"] += 1
        else:
            stats["active"] += 1
        if new["status"] == "active" and old_total and new_total and old_total != new_total:
            new["old_total"] = ad.get("old_total") or old_total
            arrow = "📉" if new_total < old_total else "📈"
            over = " (выше бюджета)" if new_total > cfg["search"]["max_total_pln"] else ""
            notes.append(f"{arrow} Цена изменилась: {fmt_pln(old_total)} → <b>{fmt_pln(new_total)} zł</b>{over}")
        if new["status"] == "active" and ad.get("free_from") != new.get("free_from"):
            notes.append(f"📅 Дата заезда теперь: {fmt_date(new.get('free_from'), today)}")
        for k in ("msg_id", "is_media", "posted_at"):
            new[k] = ad.get(k)
        new["last_check"] = now.isoformat()
        if notes and tg and ad.get("msg_id"):
            stats["changed"] += 1
            tg.edit_card(ad["msg_id"], ad.get("is_media", True), build_caption(new, cfg, today, state.get("market")))
            tg.reply(ad["msg_id"], "\n".join(notes))
            time.sleep(1)
        state["ads"][ad_id] = new
    return stats


def post_pending(cfg: dict, state: dict, tg: Telegram, now: datetime, today: date) -> int:
    pref = cfg["search"].get("preferred_rooms")
    # сначала предпочтительные комнаты, внутри — новые первыми
    queue = list(state["pending"].values())
    queue.sort(key=lambda a: a.get("created") or "", reverse=True)
    queue.sort(key=lambda a: a.get("rooms") != pref)
    posted = 0
    for ad in queue[: cfg["run"]["max_posts_per_run"]]:
        photos = download_photos(ad.get("images", []), cfg["run"]["photos_per_ad"])
        msg_id, is_media = tg.send_card(build_caption(ad, cfg, today, state.get("market")), photos)
        if msg_id is None:
            log("не удалось отправить", ad["id"])
            continue
        ad.update(msg_id=msg_id, is_media=is_media, posted_at=now.isoformat(), last_check=now.isoformat())
        state["ads"][ad["id"]] = ad
        del state["pending"][ad["id"]]
        posted += 1
        save_state(state)
        time.sleep(max(4, 3 * len(photos)))  # лимит Telegram ~20 сообщений/мин на группу; фото альбома считаются отдельно
    return posted


def update_summary(cfg: dict, state: dict, tg: Telegram, now: datetime, stats: dict, posted: int):
    s = cfg["search"]
    rooms = "–".join(str(r) for r in (min(s["rooms"]), max(s["rooms"]))) if len(s["rooms"]) > 1 else str(s["rooms"][0])
    full_at = datetime.fromisoformat(state["last_full"]).strftime("%H:%M") if state.get("last_full") else "—"
    active = sum(1 for a in state["ads"].values() if a.get("status") == "active")
    st = state.setdefault("today", {})
    day = now.date().isoformat()
    if st.get("date") != day:
        st.clear()
        st.update(date=day, posted=0, removed=0)
    st["posted"] += posted
    st["removed"] += stats["removed"]
    text = (f"📋 <b>Квартиры · {rooms} комн. · до {fmt_pln(s['max_total_pln'])} zł всего</b>\n"
            f"🔄 Новые: {now.strftime('%H:%M')} · статусы: {full_at}\n"
            f"🟢 Доступно в ленте: {active}\n"
            f"🆕 Сегодня новых: {st['posted']}"
            + (f" · в очереди {len(state['pending'])}" if state["pending"] else "") + "\n"
            f"🔴 Сегодня снято: {st['removed']}")
    mid = state.get("summary_msg_id")
    if mid:
        r = tg.call("editMessageText", {"chat_id": tg.chat_id, "message_id": mid, "text": text, "parse_mode": "HTML"})
        if r.get("ok") or "not modified" in (r.get("description") or ""):
            return
    r = tg.call("sendMessage", {"chat_id": tg.chat_id, "text": text, "parse_mode": "HTML",
                                "disable_notification": True})
    if r.get("ok"):
        state["summary_msg_id"] = r["result"]["message_id"]
        tg.call("pinChatMessage", {"chat_id": tg.chat_id, "message_id": state["summary_msg_id"],
                                   "disable_notification": True})


def prune(state: dict, now: datetime, cfg: dict):
    old = now - timedelta(days=14)
    state["rejected"] = {k: v for k, v in state["rejected"].items() if datetime.fromisoformat(v[1]) > old}
    gone = now - timedelta(days=cfg["run"]["track_days"] + 14)
    state["ads"] = {k: v for k, v in state["ads"].items() if datetime.fromisoformat(v["posted_at"]) > gone}
    stale = now - timedelta(days=2)
    state["pending"] = {k: v for k, v in state["pending"].items()
                        if datetime.fromisoformat(v.get("queued_at", now.isoformat())) > stale}


def print_chat_ids(token: str):
    r = Telegram(token, "").call("getUpdates", {"allowed_updates": ["message", "my_chat_member"]})
    chats = {}
    for u in r.get("result", []):
        for key in ("message", "my_chat_member", "channel_post"):
            c = (u.get(key) or {}).get("chat")
            if c:
                chats[c["id"]] = c.get("title") or c.get("username") or c.get("first_name")
    if not chats:
        print("Чатов не найдено. Добавьте бота в группу и напишите там любое сообщение, затем повторите.")
    for cid, title in chats.items():
        print(f"{cid}\t{title}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true", help="ничего не отправлять и не сохранять")
    ap.add_argument("--chat-id", action="store_true", help="показать id чатов бота")
    ap.add_argument("--max-pages", type=int)
    args = ap.parse_args()

    load_env()
    cfg = tomllib.loads((ROOT / "config.toml").read_text())
    if args.max_pages:
        cfg["run"]["max_pages"] = args.max_pages
    token, chat = os.environ.get("TELEGRAM_BOT_TOKEN"), os.environ.get("TELEGRAM_CHAT_ID")
    if args.chat_id:
        if not token:
            sys.exit("Нужен TELEGRAM_BOT_TOKEN")
        return print_chat_ids(token)

    now = datetime.now(TZ)
    today = now.date()
    state = load_state() if not args.dry_run else {"ads": {}, "rejected": {}, "pending": {}}

    every = cfg["run"].get("full_check_every_min", 60)
    last_full = state.get("last_full")
    full = not last_full or now - datetime.fromisoformat(last_full) >= timedelta(minutes=every - 5)
    log("полная проверка (все объявления + статусы)" if full else "быстрая проверка (только новые)")
    listing, complete = fetch_listing(cfg, None if full else new_cutoff(cfg, state, now))
    scan_ok = bool(listing)
    if full and complete:
        state["market"] = compute_market(listing)
    passed = scan(cfg, state, listing, now, today)
    seen_keys = set().union(*(dedup_keys(a) for a in list(state["ads"].values()) + list(state["pending"].values())))
    unique = []
    for ad in passed:
        if dedup_keys(ad) & seen_keys:  # та же квартира уже была в ленте — не повторяем
            state["rejected"][ad["id"]] = ["duplicate", now.isoformat()]
            log(f"  ≈ {ad['id']} дубликат: {ad['title'][:60]}")
            continue
        seen_keys |= dedup_keys(ad)
        ad["queued_at"] = now.isoformat()
        state["pending"][ad["id"]] = ad
        unique.append(ad)
    passed = unique
    for ad_id, ad in list(state["pending"].items()):
        reason = full_reject(ad, cfg, today)
        if reason:
            state["rejected"][ad_id] = [reason, now.isoformat()]
            del state["pending"][ad_id]
            log(f"  − из очереди {ad_id} {reason}: {ad.get('title', '')[:50]}")

    if args.dry_run:
        log(f"DRY RUN: подходит {len(passed)} объявлений, первые {cfg['run']['max_posts_per_run']}:")
        for ad in passed[: cfg["run"]["max_posts_per_run"]]:
            print("\n" + "─" * 50 + "\n" + re.sub(r"<[^>]+>", "", build_caption(ad, cfg, today, state.get("market")))
                  + f"\n[фото: {len(ad.get('images', []))}]")
        return

    if not token or not chat:
        sys.exit("Нужны TELEGRAM_BOT_TOKEN и TELEGRAM_CHAT_ID (env или .env)")
    tg = Telegram(token, chat)
    if full:
        stats = check_statuses(cfg, state, tg, listing, complete, now, today)
        if complete:
            state["last_full"] = now.isoformat()
    else:
        stats = {"removed": 0, "changed": 0,
                 "active": sum(1 for a in state["ads"].values() if a.get("status") == "active")}
    posted = post_pending(cfg, state, tg, now, today)
    update_summary(cfg, state, tg, now, stats, posted)
    if scan_ok:  # если Otodom не ответил, в следующий раз смотрим с прошлой успешной точки
        state["last_run"] = now.isoformat()
    prune(state, now, cfg)
    save_state(state)
    log(f"готово: опубликовано {posted}, снято {stats['removed']}, изменений {stats['changed']}, "
        f"в очереди {len(state['pending'])}")


if __name__ == "__main__":
    main()
