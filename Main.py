from __future__ import annotations

import base64
import json
import math
import random
import re
import secrets
import threading
import time
import unicodedata
from typing import Any, Dict, List, Optional, Tuple

import requests
from kivy.app import App
from kivy.clock import Clock
from kivy.core.window import Window
from kivy.metrics import dp
from kivy.uix.boxlayout import BoxLayout
from kivy.uix.button import Button
from kivy.uix.checkbox import CheckBox
from kivy.uix.label import Label
from kivy.uix.scrollview import ScrollView
from kivy.uix.textinput import TextInput

Window.softinput_mode = "below_target"

TGO_WEB_BASE = "https://tgoyemek.com"
TGO_SANTRAL_BASE = "https://api.tgoapis.com/web-user-apimemberaddress-santral"
TGO_USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/124.0.0.0 Safari/537.36"
)


def sanitize_text(val: Any) -> str:
    s = unicodedata.normalize("NFC", str(val or ""))
    s = re.sub(r"[\u200b-\u200f\u202a-\u202e\u2060-\u206f\ufeff\u00ad]", "", s)
    s = re.sub(r"[\u00a0\u1680\u2000-\u200a\u202f\u205f\u3000]", " ", s)
    s = re.sub(r"[\r\n\t]+", " ", s)
    s = re.sub(r"[\x00-\x1f\x7f-\x9f]", "", s)
    return re.sub(r" {2,}", " ", s).strip()


def sanitize_person_name(val: Any) -> str:
    s = unicodedata.normalize("NFKC", sanitize_text(val))
    s = re.sub(r"[^A-Za-zÇĞİÖŞÜçğıöşü ]+", " ", s)
    return re.sub(r"\s+", " ", s).strip()[:29]


def inject_ascii_space(val: str, enabled: bool) -> str:
    cleaned = sanitize_text(val)
    if not cleaned or not enabled:
        return cleaned
    spaces = [i for i, ch in enumerate(cleaned) if ch == " "]
    modes = ["prefix", "suffix", "inner"] if spaces else ["prefix", "suffix"]
    mode = random.choice(modes)
    if mode == "prefix":
        return " " + cleaned
    if mode == "suffix":
        return cleaned + " "
    pick = random.choice(spaces)
    return cleaned[: pick + 1] + " " + cleaned[pick + 1 :]


def jitter_coords(lat: float, lng: float, radius_m: float = 5.0, enabled: bool = True) -> Tuple[float, float]:
    if not enabled or radius_m <= 0:
        return lat, lng
    m_lat = 111320.0
    m_lng = 111320.0 * max(0.1, math.cos(math.radians(lat)))
    angle = random.uniform(0.0, 2.0 * math.pi)
    dist = math.sqrt(random.random()) * radius_m
    return lat + (dist * math.cos(angle)) / m_lat, lng + (dist * math.sin(angle)) / m_lng


def normalize_country_code(val: str) -> str:
    cc = re.sub(r"[^0-9+]", "", str(val or "+44"))
    if not cc:
        return "+44"
    if not cc.startswith("+"):
        cc = "+" + cc.lstrip("0")
    return cc or "+44"


def normalize_phone_digits(phone: str, country_code: str) -> str:
    digits = re.sub(r"\D", "", str(phone or ""))
    cc_digits = normalize_country_code(country_code).lstrip("+")
    if cc_digits and digits.startswith("00" + cc_digits):
        digits = digits[2 + len(cc_digits) :]
    elif cc_digits and digits.startswith(cc_digits) and len(digits) >= 11:
        digits = digits[len(cc_digits) :]
    digits = digits.lstrip("0")
    if len(digits) < 6 or len(digits) > 15:
        raise ValueError("Geçerli bir telefon numarası giriniz (ülke kodu hariç 6-15 rakam).")
    return digits


def _norm_loc(name: str) -> str:
    s = str(name or "").replace("İ", "i").replace("I", "ı").lower()
    tr = str.maketrans("çğıöşü", "cgiosu")
    return re.sub(r"[^a-z0-9]", "", s.translate(tr))


def _strip_suffix(norm: str) -> str:
    return re.sub(r"(mahallesi|mahalle|mah|ilcesi|ilce|belediyesi|merkez|koyu|koy)$", "", norm)


def _levenshtein(a: str, b: str) -> int:
    if a == b:
        return 0
    if not a:
        return len(b)
    if not b:
        return len(a)
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        cur = [i]
        for j, cb in enumerate(b, 1):
            cur.append(min(cur[j - 1] + 1, prev[j] + 1, prev[j - 1] + (0 if ca == cb else 1)))
        prev = cur
    return prev[-1]


def find_location(items: List[Dict[str, Any]], target_name: str) -> Optional[Dict[str, Any]]:
    raw_main = str(target_name or "").split("(")[0].strip()
    t_full = _norm_loc(target_name)
    t_core = _strip_suffix(_norm_loc(raw_main))
    best: Optional[Dict[str, Any]] = None
    best_dist = 9999
    for item in items:
        cand = str(item.get("name") or "")
        c_full = _norm_loc(cand)
        c_core = _strip_suffix(_norm_loc(cand.split("(")[0].strip()))
        if c_full == t_full or (t_core and c_core == t_core):
            return item
        if len(t_core) >= 4 and len(c_core) >= 4 and (c_core in t_core or t_core in c_core):
            d = abs(len(c_core) - len(t_core))
            if d < best_dist:
                best_dist = d
                best = item
            continue
        d = _levenshtein(c_core or c_full, t_core or t_full)
        if d < best_dist and d <= max(2, int(len(t_core or t_full) * 0.3)):
            best_dist = d
            best = item
    return best


def decode_jwt_payload(tok: str) -> Dict[str, Any]:
    clean = re.sub(r"^bearer\s+", "", str(tok or "").strip(), flags=re.IGNORECASE).strip()
    parts = clean.split(".")
    if len(parts) < 2:
        return {}
    b64 = parts[1].replace("-", "+").replace("_", "/")
    b64 += "=" * ((4 - len(b64) % 4) % 4)
    try:
        return json.loads(base64.b64decode(b64).decode("utf-8", errors="ignore"))
    except Exception:
        return {}


def extract_error(parsed: Any, fallback: str) -> str:
    if isinstance(parsed, list) and parsed:
        first = parsed[0]
        if isinstance(first, dict):
            return str(first.get("errorMessage") or first.get("message") or fallback)
        return str(first)
    if isinstance(parsed, dict):
        return str(parsed.get("errorMessage") or parsed.get("message") or parsed.get("error") or fallback)
    return fallback


class ForeignPhoneAddressBot:
    def __init__(self, timeout: int = 20) -> None:
        self.timeout = timeout
        self.session = requests.Session()
        self.token: str = ""

    def set_token(self, token: str) -> Dict[str, Any]:
        clean = re.sub(r"^bearer\s+", "", str(token or "").strip(), flags=re.IGNORECASE).strip()
        claims = decode_jwt_payload(clean)
        exp = int(claims.get("exp") or 0)
        if exp and time.time() >= exp:
            raise RuntimeError("Verilen token süresi dolmuş görünüyor.")
        self.token = clean
        return claims

    def _api_headers(self) -> Dict[str, str]:
        if not self.token:
            raise RuntimeError("Önce giriş yapın veya token verin.")
        return {
            "Authorization": f"Bearer {self.token}",
            "Content-Type": "application/json",
            "Accept": "application/json, text/plain, */*",
            "Origin": TGO_WEB_BASE,
            "Referer": f"{TGO_WEB_BASE}/",
            "User-Agent": TGO_USER_AGENT,
        }

    def login(self, email: str, password: str, otp_code: str = "") -> Dict[str, Any]:
        clean_email = sanitize_text(email).replace("İ", "i").lower()
        self.session.get(
            f"{TGO_WEB_BASE}/giris",
            headers={"User-Agent": TGO_USER_AGENT, "Accept": "text/html,application/xhtml+xml"},
            timeout=self.timeout,
        )
        r_csrf = self.session.get(
            f"{TGO_WEB_BASE}/api/auth/csrf",
            headers={"User-Agent": TGO_USER_AGENT, "Accept": "application/json", "Referer": f"{TGO_WEB_BASE}/giris"},
            timeout=self.timeout,
        )
        csrf_token = ""
        try:
            csrf_token = (r_csrf.json() or {}).get("csrfToken", "")
        except Exception:
            pass
        if csrf_token:
            self.session.cookies.set("tgo-csrf-token", csrf_token, domain="tgoyemek.com")

        body: Dict[str, Any] = {"username": clean_email, "password": password, "csrfToken": csrf_token}
        if otp_code:
            body["otpCode"] = re.sub(r"\D", "", otp_code)

        r_login = self.session.post(
            f"{TGO_WEB_BASE}/api/auth/login",
            headers={
                "User-Agent": TGO_USER_AGENT,
                "Content-Type": "text/plain;charset=UTF-8",
                "Accept": "*/*",
                "Origin": TGO_WEB_BASE,
                "Referer": f"{TGO_WEB_BASE}/giris?callbackUrl=%2F",
            },
            data=json.dumps(body),
            timeout=self.timeout,
        )
        data: Any = {}
        try:
            data = r_login.json()
        except Exception:
            pass

        if r_login.status_code not in (200, 201) or (isinstance(data, dict) and data.get("ok") is False):
            if isinstance(data, dict) and (data.get("requires2FA") or data.get("type") == "TWO_FACTOR"):
                raise RuntimeError("2FA doğrulama kodu gerekli. Lütfen 2FA kodu alanını doldurun.")
            raise RuntimeError(extract_error(data, f"Giriş başarısız (HTTP {r_login.status_code})"))

        tok = self.session.cookies.get("tgo-token") or self.session.cookies.get("token")
        if not tok and r_login.headers.get("set-cookie"):
            m = re.search(r"tgo-token=([^;]+)", r_login.headers.get("set-cookie", ""))
            if m:
                tok = m.group(1).strip()
        if not tok and isinstance(data, dict):
            for key in ("token", "accessToken", "jwt", "tgoToken"):
                if data.get(key):
                    tok = str(data[key]).strip()
                    break
        if not tok:
            raise RuntimeError("Giriş başarılı ancak tgo-token alınamadı.")
        return self.set_token(tok)

    def resolve_location_ids(self, city: str, district: str, neighborhood: str) -> Tuple[int, int, int, str]:
        h = self._api_headers()
        rc = self.session.get(f"{TGO_SANTRAL_BASE}/cities", headers=h, timeout=self.timeout)
        if rc.status_code != 200:
            raise RuntimeError(f"İl listesi alınamadı (HTTP {rc.status_code})")
        c_raw = rc.json()
        cities = c_raw if isinstance(c_raw, list) else (c_raw.get("cities") or [])
        m_city = find_location(cities, city)
        if not m_city:
            raise RuntimeError(f"TGO Santral'da '{city}' ili bulunamadı.")
        city_id = int(m_city.get("id") or m_city.get("cityCode") or m_city.get("code"))

        rd = self.session.get(f"{TGO_SANTRAL_BASE}/cities/{city_id}/districts", headers=h, timeout=self.timeout)
        if rd.status_code != 200:
            raise RuntimeError(f"İlçe listesi alınamadı (HTTP {rd.status_code})")
        d_raw = rd.json()
        districts = d_raw if isinstance(d_raw, list) else (d_raw.get("districts") or [])
        m_dist = find_location(districts, district)
        if not m_dist:
            raise RuntimeError(f"'{city}' altında '{district}' ilçesi bulunamadı.")
        dist_id = int(m_dist.get("id") or m_dist.get("districtId"))

        rn = self.session.get(f"{TGO_SANTRAL_BASE}/districts/{dist_id}/neighborhoods", headers=h, timeout=self.timeout)
        if rn.status_code != 200:
            raise RuntimeError(f"Mahalle listesi alınamadı (HTTP {rn.status_code})")
        n_raw = rn.json()
        neighs = n_raw if isinstance(n_raw, list) else (n_raw.get("neighborhoods") or [])
        m_neigh = find_location(neighs, neighborhood)
        if not m_neigh:
            raise RuntimeError(f"'{district}' altında '{neighborhood}' mahallesi bulunamadı.")
        neigh_id = int(m_neigh.get("id") or m_neigh.get("neighborhoodId"))
        return city_id, dist_id, neigh_id, str(m_neigh.get("name") or neighborhood)

    def build_payload(
        self,
        address: Dict[str, Any],
        country_code: str,
        phone: str,
        city_id: int,
        district_id: int,
        neighborhood_id: int,
        matched_neighborhood: str,
        random_spaces: bool = True,
        gps_jitter: bool = True,
        random_title: bool = False,
    ) -> Dict[str, Any]:
        cc = normalize_country_code(country_code)
        norm_phone = normalize_phone_digits(phone, cc)
        lat, lng = jitter_coords(float(address["latitude"]), float(address["longitude"]), 5.0, gps_jitter)

        first = sanitize_person_name(address.get("firstName")) or "Ali"
        last = sanitize_person_name(address.get("lastName")) or "Kaya"
        building = sanitize_text(address.get("building"))
        floor = sanitize_text(address.get("floor")) or "1"
        apartment = sanitize_text(address.get("apartment")) or "1"
        street = sanitize_text(address.get("street"))
        raw_type = sanitize_text(address.get("type") or "Ev") or "Ev"
        raw_desc = sanitize_text(address.get("description") or raw_type)[:200] or raw_type
        raw_line = f"{sanitize_text(matched_neighborhood)}, {street} No:{building}".strip()
        title = secrets.token_hex(3) if random_title else raw_type

        return {
            "name": inject_ascii_space(first, random_spaces),
            "surname": inject_ascii_space(last, random_spaces),
            "apartmentNumber": inject_ascii_space(building, random_spaces),
            "floor": inject_ascii_space(floor, random_spaces),
            "doorNumber": inject_ascii_space(apartment, random_spaces),
            "addressName": inject_ascii_space(title, random_spaces),
            "addressDescription": inject_ascii_space(raw_desc, random_spaces),
            "addressLine": inject_ascii_space(raw_line, random_spaces),
            "phone": norm_phone,
            "countryPhoneCode": cc,
            "cityId": city_id,
            "districtId": district_id,
            "neighborhoodId": neighborhood_id,
            "latitude": f"{lat:.6f}",
            "longitude": f"{lng:.6f}",
            "countryCode": "TR",
            "elevatorAvailable": True,
        }

    def post_address(self, payload: Dict[str, Any], phone_otp: Optional[str] = None) -> Tuple[int, Any]:
        body = dict(payload)
        if phone_otp:
            body["phoneOtp"] = re.sub(r"\D", "", phone_otp)
        else:
            body.pop("phoneOtp", None)
        r = self.session.post(
            f"{TGO_SANTRAL_BASE}/addresses",
            headers=self._api_headers(),
            json=body,
            timeout=self.timeout,
        )
        try:
            parsed = r.json() if r.text else None
        except Exception:
            parsed = r.text
        return r.status_code, parsed

    def delete_other_addresses(self, keep_id: int) -> int:
        h = self._api_headers()
        r = self.session.get(f"{TGO_SANTRAL_BASE}/addresses", headers=h, timeout=self.timeout)
        if r.status_code != 200:
            return 0
        raw = r.json()
        items = raw if isinstance(raw, list) else (raw.get("addresses") or [])
        deleted = 0
        for item in items:
            aid = int(item.get("id") or item.get("addressId") or 0)
            if aid > 0 and aid != keep_id:
                dr = self.session.delete(f"{TGO_SANTRAL_BASE}/addresses/{aid}", headers=h, timeout=self.timeout)
                if dr.status_code in (200, 204):
                    deleted += 1
                time.sleep(0.3)
        return deleted


class AdresBotApp(App):
    def build(self):
        self.title = "Adres Yönetimi"
        self.bot = ForeignPhoneAddressBot()
        self.pending_payload: Optional[Dict[str, Any]] = None

        root = BoxLayout(orientation="vertical", padding=dp(12), spacing=dp(8))
        scroll = ScrollView(size_hint=(1, 1))
        form = BoxLayout(orientation="vertical", spacing=dp(8), size_hint_y=None)
        form.bind(minimum_height=form.setter("height"))

        def add_field(label_text: str, default: str = "", password: bool = False, multiline: bool = False) -> TextInput:
            lbl = Label(
                text=label_text,
                size_hint_y=None,
                height=dp(22),
                halign="left",
                valign="middle",
                font_size=dp(13),
            )
            lbl.bind(size=lbl.setter("text_size"))
            inp = TextInput(
                text=default,
                password=password,
                multiline=multiline,
                size_hint_y=None,
                height=dp(44 if not multiline else 64),
                font_size=dp(14),
                padding=[dp(8), dp(10)],
            )
            form.add_widget(lbl)
            form.add_widget(inp)
            return inp

        def add_toggle(label_text: str, active: bool = False) -> CheckBox:
            row = BoxLayout(orientation="horizontal", size_hint_y=None, height=dp(34), spacing=dp(8))
            cb = CheckBox(active=active, size_hint=(None, 1), width=dp(34))
            lbl = Label(text=label_text, halign="left", valign="middle", font_size=dp(13))
            lbl.bind(size=lbl.setter("text_size"))
            row.add_widget(cb)
            row.add_widget(lbl)
            form.add_widget(row)
            return cb

        self.in_token = add_field("tgo-token JWT (veya aşağıdan e-posta/şifre girin):")
        self.in_email = add_field("E-posta (token boşsa):")
        self.in_password = add_field("Şifre:", password=True)
        self.in_2fa = add_field("2FA Kodu (gerekirse):")

        self.in_cc = add_field("Ülke Kodu (örn. +44):", "+44")
        self.in_phone = add_field("Telefon Numarası (ülke kodu ve 0 olmadan):")

        self.in_first = add_field("Ad:", "Ali")
        self.in_last = add_field("Soyad:", "Kaya")
        self.in_city = add_field("İl:", "İstanbul")
        self.in_district = add_field("İlçe:", "Kadıköy")
        self.in_neigh = add_field("Mahalle:", "Caferağa")
        self.in_street = add_field("Cadde / Sokak:", "Moda Cad.")
        self.in_building = add_field("Bina No:", "12")
        self.in_floor = add_field("Kat:", "3")
        self.in_apt = add_field("Daire:", "7")
        self.in_type = add_field("Adres Başlığı:", "Ev")
        self.in_desc = add_field("Adres Tarifi:", "Zil 7")
        self.in_lat = add_field("Enlem (Latitude):", "40.987654")
        self.in_lng = add_field("Boylam (Longitude):", "29.028123")

        self.cb_spaces = add_toggle("Rastgele boşluk ekle", True)
        self.cb_jitter = add_toggle("±5m GPS kaydırma", True)
        self.cb_rand_title = add_toggle("Rastgele 6 haneli başlık", False)
        self.cb_delete_old = add_toggle("Eski adresleri sil", False)

        btn_send = Button(
            text="Adres Ekle / SMS Gönder",
            size_hint_y=None,
            height=dp(48),
            background_color=(0.15, 0.55, 0.85, 1),
            font_size=dp(15),
        )
        btn_send.bind(on_press=self.on_send_pressed)
        form.add_widget(btn_send)

        self.in_otp = add_field("Gelen SMS Onay Kodu:")
        otp_row = BoxLayout(orientation="horizontal", size_hint_y=None, height=dp(44), spacing=dp(8))
        btn_verify = Button(text="SMS Kodunu Onayla", background_color=(0.18, 0.65, 0.35, 1), font_size=dp(14))
        btn_resend = Button(text="Tekrar SMS İste", background_color=(0.55, 0.55, 0.55, 1), font_size=dp(14))
        btn_verify.bind(on_press=self.on_verify_pressed)
        btn_resend.bind(on_press=self.on_resend_pressed)
        otp_row.add_widget(btn_verify)
        otp_row.add_widget(btn_resend)
        form.add_widget(otp_row)

        self.log_box = TextInput(
            text="Hazır. Bilgileri doldurup 'Adres Ekle' butonuna basın.\n",
            readonly=True,
            size_hint_y=None,
            height=dp(160),
            font_size=dp(12),
        )
        form.add_widget(self.log_box)

        scroll.add_widget(form)
        root.add_widget(scroll)
        return root

    def log(self, msg: str) -> None:
        Clock.schedule_once(lambda *_: self._append_log(msg))

    def _append_log(self, msg: str) -> None:
        self.log_box.text += msg + "\n"
        self.log_box.cursor = (0, len(self.log_box.text))

    def _authenticate(self) -> None:
        tok = self.in_token.text.strip()
        if tok:
            claims = self.bot.set_token(tok)
            self.log(f"[+] Token yüklendi | UserID: {claims.get('userId', '-')}")
            return
        email = self.in_email.text.strip()
        pw = self.in_password.text.strip()
        if not email or not pw:
            raise RuntimeError("Token veya e-posta + şifre girmelisiniz.")
        claims = self.bot.login(email, pw, otp_code=self.in_2fa.text.strip())
        self.log(f"[+] Giriş başarılı | UserID: {claims.get('userId', '-')}")

    def on_send_pressed(self, _instance) -> None:
        threading.Thread(target=self._run_send, daemon=True).start()

    def _run_send(self) -> None:
        try:
            self._authenticate()
            address = {
                "firstName": self.in_first.text.strip(),
                "lastName": self.in_last.text.strip(),
                "city": self.in_city.text.strip(),
                "district": self.in_district.text.strip(),
                "neighborhood": self.in_neigh.text.strip(),
                "street": self.in_street.text.strip(),
                "building": self.in_building.text.strip(),
                "floor": self.in_floor.text.strip(),
                "apartment": self.in_apt.text.strip(),
                "type": self.in_type.text.strip(),
                "description": self.in_desc.text.strip(),
                "latitude": float(self.in_lat.text.strip().replace(",", ".")),
                "longitude": float(self.in_lng.text.strip().replace(",", ".")),
            }
            self.log(f"[*] Konum eşleştiriliyor: {address['city']} / {address['district']} / {address['neighborhood']}")
            city_id, dist_id, neigh_id, matched_neigh = self.bot.resolve_location_ids(
                address["city"], address["district"], address["neighborhood"]
            )
            self.log(f"[+] Eşleşti -> city={city_id}, dist={dist_id}, neigh={neigh_id}")

            payload = self.bot.build_payload(
                address=address,
                country_code=self.in_cc.text.strip(),
                phone=self.in_phone.text.strip(),
                city_id=city_id,
                district_id=dist_id,
                neighborhood_id=neigh_id,
                matched_neighborhood=matched_neigh,
                random_spaces=self.cb_spaces.active,
                gps_jitter=self.cb_jitter.active,
                random_title=self.cb_rand_title.active,
            )
            self.pending_payload = payload
            self.log(f"[*] Adres gönderiliyor ({payload['countryPhoneCode']} {payload['phone']})...")
            status, parsed = self.bot.post_address(payload)
            first = parsed[0] if isinstance(parsed, list) and parsed else (parsed if isinstance(parsed, dict) else {})

            if status in (200, 201):
                aid = int((parsed.get("id") if isinstance(parsed, dict) else first.get("id")) or 0)
                self.log(f"[+] Adres SMS gerekmeden eklendi! ID: {aid}")
                if self.cb_delete_old.active and aid:
                    deleted = self.bot.delete_other_addresses(aid)
                    self.log(f"[+] {deleted} eski adres silindi.")
                return

            if status == 429:
                wait_s = int(first.get("resendRemainingSeconds") or first.get("expiryTime") or 60)
                self.log(f"[!] Hız sınırı (429): {extract_error(parsed, f'{wait_s} sn bekleyin.')}")
                return

            if status in (412, 428):
                masked = first.get("phoneNumberMasked") or f"{payload['countryPhoneCode']} {payload['phone']}"
                retries = first.get("retryCount") or 5
                self.log(f"[+] SMS gönderildi -> {masked} | Kalan Hak: {retries}")
                self.log("[*] Gelen kodu 'Gelen SMS Onay Kodu' kutusuna yazıp onaylayın.")
                return

            self.log(f"[!] Eklenemedi (HTTP {status}): {extract_error(parsed, str(parsed))}")
        except Exception as exc:
            self.log(f"[!] Hata: {exc}")

    def on_verify_pressed(self, _instance) -> None:
        threading.Thread(target=self._run_verify, daemon=True).start()

    def _run_verify(self) -> None:
        try:
            if not self.pending_payload:
                self.log("[!] Önce 'Adres Ekle / SMS Gönder' butonuna basın.")
                return
            code = self.in_otp.text.strip()
            if not code:
                self.log("[!] Lütfen SMS kodunu girin.")
                return
            st2, pr2 = self.bot.post_address(self.pending_payload, phone_otp=code)
            f2 = pr2[0] if isinstance(pr2, list) and pr2 else (pr2 if isinstance(pr2, dict) else {})
            if st2 in (200, 201):
                aid = int((pr2.get("id") if isinstance(pr2, dict) else f2.get("id")) or 0)
                self.log(f"[+] BAŞARILI! Adres eklendi. ID: {aid}")
                if self.cb_delete_old.active and aid:
                    deleted = self.bot.delete_other_addresses(aid)
                    self.log(f"[+] {deleted} eski adres silindi.")
                return
            if st2 in (412, 428):
                rem = f2.get("retryCount", "?")
                self.log(f"[!] Kod hatalı (Kalan Hak: {rem}): {extract_error(pr2, 'Tekrar deneyin.')}")
                return
            self.log(f"[!] Doğrulama hatası (HTTP {st2}): {extract_error(pr2, str(pr2))}")
        except Exception as exc:
            self.log(f"[!] Hata: {exc}")

    def on_resend_pressed(self, _instance) -> None:
        threading.Thread(target=self._run_resend, daemon=True).start()

    def _run_resend(self) -> None:
        try:
            if not self.pending_payload:
                self.log("[!] Önce 'Adres Ekle / SMS Gönder' butonuna basın.")
                return
            st_r, pr_r = self.bot.post_address(self.pending_payload)
            self.log(f"[*] Tekrar SMS yanıtı: HTTP {st_r} - {extract_error(pr_r, 'Gönderildi')}")
        except Exception as exc:
            self.log(f"[!] Hata: {exc}")


if __name__ == "__main__":
    AdresBotApp().run()