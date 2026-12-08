#!/usr/bin/env python3
"""
CapitolPulse Daily Automated Agent (v4)
- Module 1 (Tab 1): Direct free scraping of House Clerk XML/PDF & Senate eFD HTML (last 14 days)
- Module 2 (Tab 2): Direct SEC EDGAR Form 4 XML (Direct Personal Code P >$1M, >10% pos inc, >=2% YoY buyback)
- Module 3 (Tab 3): Targeted Exit-Alert Scanner for user's imitated_positions.json
  * Runs on EVERY execution
  * Scans House/Senate PTRs for any Sale / Sale (Partial) / Sale (Full) / Exchange by imitated politicians
  * Scans SEC EDGAR issuer-specific Form 4s (via company_tickers.json + data.sec.gov/submissions/) for any
    unloading/disposition (Codes S, D, G, J, K, U with A/D flag = 'D') by imitated insiders
  * Triggers HIGH PRIORITY RED ALERTS in data.json and elevates Gmail subject to [URGENT EXIT ALERT]
"""

import datetime
import io
import json
import os
import re
import smtplib
import time
import xml.etree.ElementTree as ET
import zipfile
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from pathlib import Path

import pdfplumber
import requests
import yfinance as yf
from bs4 import BeautifulSoup

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------
BASE_DIR = Path(__file__).resolve().parent
DATA_FILE = BASE_DIR / "data.json"
PROFILES_FILE = BASE_DIR / "congress_profiles.json"
IMITATED_FILE = BASE_DIR / "imitated_positions.json"

CONGRESS_LOOKBACK_DAYS = 30
INSIDER_LOOKBACK_DAYS = 90
MIN_INSIDER_USD = 1_000_000
MIN_POSITION_INCREASE_PCT = 10.0
MIN_SHARE_REDUCTION_PCT = 2.0  # 2% to 3%+ annual net share count reduction

# SEC Form 4 disposition codes representing a sale or unloading of shares
# S=Open-market sale, D=Disposition to issuer, G=Gift out, J=Other disposition, K=Equity swap, U=Tender
UNLOAD_FORM4_CODES = {
    "S": "Open-Market / Private Sale",
    "D": "Disposition to Issuer",
    "G": "Bona Fide Gift (Disposed)",
    "J": "Other Disposition / Transfer Out",
    "K": "Equity Swap / Hedge Unload",
    "U": "Tender of Shares (Change of Control)",
}

SEC_USER_AGENT = os.environ.get(
    "SEC_USER_AGENT", "CapitolPulseResearch engle.jonathan@gmail.com"
)
SMTP_EMAIL = os.environ.get("SMTP_EMAIL", "").strip()
SMTP_APP_PASSWORD = os.environ.get("SMTP_APP_PASSWORD", "").strip()
RECIPIENT_EMAIL = os.environ.get("RECIPIENT_EMAIL", "engle.jonathan@gmail.com").strip()

NOW_UTC = datetime.datetime.now(datetime.timezone.utc)
TODAY = NOW_UTC.date()
CONGRESS_CUTOFF = TODAY - datetime.timedelta(days=CONGRESS_LOOKBACK_DAYS)
INSIDER_CUTOFF = TODAY - datetime.timedelta(days=INSIDER_LOOKBACK_DAYS)

TICKER_RE = re.compile(r"\(([A-Z]{1,5})\)")
AMOUNT_RE = re.compile(r"\$[\d,]+\s*-\s*\$[\d,]+")
DATE_RE = re.compile(r"\b(\d{1,2}/\d{1,2}/\d{4})\b")


# ---------------------------------------------------------------------------
# Name Matching & Market Data Helpers
# ---------------------------------------------------------------------------
def names_match(query_name: str, filing_name: str) -> bool:
    """Fuzzy token match handling 'First Last', 'LAST FIRST', middle initials, etc."""
    q_tokens = [t for t in re.findall(r"[a-z]+", query_name.lower()) if len(t) > 1]
    f_tokens = [t for t in re.findall(r"[a-z]+", filing_name.lower()) if len(t) > 1]
    if not q_tokens or not f_tokens:
        return False
    # Require last name match + at least first name initial or full first name
    q_set, f_set = set(q_tokens), set(f_tokens)
    overlap = q_set.intersection(f_set)
    if len(q_tokens) == 1:
        return q_tokens[0] in f_set
    return len(overlap) >= 2 or (q_tokens[-1] in f_set and any(t.startswith(q_tokens[0][0]) for t in f_tokens))


_PRICE_CACHE = {}
_CIK_MAP = None


def get_sp500_1y_return() -> float:
    try:
        hist = yf.Ticker("^GSPC").history(period="1y")
        if len(hist) >= 2:
            start = float(hist["Close"].iloc[0])
            end = float(hist["Close"].iloc[-1])
            return round(((end - start) / start) * 100.0, 2)
    except Exception as exc:
        print(f"[WARN] Could not fetch S&P 500 1Y return: {exc}")
    return 9.3


def fetch_stock_metrics(ticker: str, trade_date_str: str) -> dict:
    """Returns current price, purchase date close price, 30d sparkline, sector, and YoY share reduction."""
    ticker = ticker.upper().strip()
    cache_key = f"{ticker}:{trade_date_str}"
    if cache_key in _PRICE_CACHE:
        return _PRICE_CACHE[cache_key]

    result = {
        "company": ticker,
        "sector": "Unknown",
        "industry": "",
        "is_biotech": False,
        "purchase_price": None,
        "current_price": None,
        "pct_change": 0.0,
        "sparkline": [],
        "purchase_idx": 0,
        "net_share_reduction_yoy_pct": None,
    }

    try:
        t = yf.Ticker(ticker)
        hist = t.history(period="3mo")
        if hist.empty:
            _PRICE_CACHE[cache_key] = result
            return result

        recent = hist.tail(22)
        closes = [round(float(x), 2) for x in recent["Close"].tolist()]
        dates = [idx.date() for idx in recent.index]
        current_price = closes[-1]

        try:
            td = datetime.date.fromisoformat(trade_date_str)
        except Exception:
            td = TODAY - datetime.timedelta(days=14)

        all_dates = [idx.date() for idx in hist.index]
        purchase_price = closes[0]
        for idx, d in enumerate(all_dates):
            if d >= td:
                purchase_price = round(float(hist["Close"].iloc[idx]), 2)
                break

        purchase_idx = 0
        for i, d in enumerate(dates):
            if d >= td:
                purchase_idx = i
                break

        pct_change = round(((current_price - purchase_price) / purchase_price) * 100.0, 2) if purchase_price else 0.0

        info = t.info or {}
        sector = info.get("sector", "Unknown")
        industry = info.get("industry", "")
        company = info.get("shortName") or info.get("longName") or ticker
        is_biotech = any(
            kw in f"{sector} {industry}".lower()
            for kw in ["biotech", "pharma", "therapeutics", "drug", "healthcare"]
        )

        net_red_pct = None
        try:
            shares_df = t.get_shares_full(start=(TODAY - datetime.timedelta(days=400)).isoformat())
            if shares_df is not None and len(shares_df) >= 2:
                old_shares = float(shares_df.iloc[0])
                new_shares = float(shares_df.iloc[-1])
                if old_shares > 0:
                    net_red_pct = round(((old_shares - new_shares) / old_shares) * 100.0, 2)
        except Exception:
            pass

        result.update(
            {
                "company": company,
                "sector": industry or sector,
                "industry": industry,
                "is_biotech": is_biotech,
                "purchase_price": purchase_price,
                "current_price": current_price,
                "pct_change": pct_change,
                "sparkline": closes,
                "purchase_idx": purchase_idx,
                "net_share_reduction_yoy_pct": net_red_pct,
            }
        )
    except Exception as exc:
        print(f"[WARN] yfinance error for {ticker}: {exc}")

    _PRICE_CACHE[cache_key] = result
    return result


def get_cik_for_ticker(ticker: str) -> str:
    """Fetches official SEC ticker -> 10-digit CIK mapping."""
    global _CIK_MAP
    ticker = ticker.upper().strip()
    if _CIK_MAP is None:
        _CIK_MAP = {}
        try:
            resp = requests.get(
                "https://www.sec.gov/files/company_tickers.json",
                headers={"User-Agent": SEC_USER_AGENT},
                timeout=20,
            )
            if resp.status_code == 200:
                for item in resp.json().values():
                    t = str(item.get("ticker", "")).upper().strip()
                    cik = str(item.get("cik_str", "")).zfill(10)
                    if t:
                        _CIK_MAP[t] = cik
        except Exception as exc:
            print(f"[WARN] Failed loading SEC company_tickers.json: {exc}")
    return _CIK_MAP.get(ticker, "")


# ---------------------------------------------------------------------------
# Module 1A: Direct U.S. House Clerk Scraper (disclosures-clerk.house.gov)
# ---------------------------------------------------------------------------
def scrape_house_clerk_ptrs(year: int, lookback_days: int = CONGRESS_LOOKBACK_DAYS, target_members: list = None) -> list:
    """Downloads official House Clerk annual XML zip and parses PTR PDFs."""
    trades = []
    cutoff = TODAY - datetime.timedelta(days=lookback_days)
    zip_url = f"https://disclosures-clerk.house.gov/public_disc/financial-pdfs/{year}FD.zip"
    headers = {"User-Agent": SEC_USER_AGENT}
    print(f"[INFO] Fetching House Clerk XML index: {zip_url}")

    try:
        resp = requests.get(zip_url, headers=headers, timeout=30)
        if resp.status_code != 200:
            print(f"[WARN] House Clerk index returned HTTP {resp.status_code}")
            return trades

        with zipfile.ZipFile(io.BytesIO(resp.content)) as zf:
            xml_name = next((n for n in zf.namelist() if n.endswith(".xml")), None)
            if not xml_name:
                return trades
            root = ET.fromstring(zf.read(xml_name))

        recent_ptrs = []
        for member in root.findall("Member"):
            if (member.findtext("FilingType") or "").strip() != "P":
                continue
            filing_date_raw = (member.findtext("FilingDate") or "").strip()
            try:
                fdate = datetime.datetime.strptime(filing_date_raw, "%m/%d/%Y").date()
            except ValueError:
                continue

            first = (member.findtext("First") or "").strip()
            last = (member.findtext("Last") or "").strip()
            full_name = f"{first} {last}".strip()

            is_target = bool(target_members and any(names_match(tm, full_name) for tm in target_members))
            if fdate < cutoff and not is_target:
                continue
            # Even for targeted exit scans, keep within 180 days to stay fast
            if fdate < (TODAY - datetime.timedelta(days=180)):
                continue

            doc_id = (member.findtext("DocID") or "").strip()
            state_dst = (member.findtext("StateDst") or "").strip()
            recent_ptrs.append(
                {
                    "member": full_name,
                    "state": state_dst[:2],
                    "doc_id": doc_id,
                    "disclosure_date": fdate.isoformat(),
                    "pdf_url": f"https://disclosures-clerk.house.gov/public_disc/ptr-pdfs/{year}/{doc_id}.pdf",
                    "is_target": is_target,
                }
            )

        # Always prioritize imitated target members first
        recent_ptrs.sort(key=lambda x: (not x["is_target"], x["disclosure_date"]), reverse=False)
        print(f"[INFO] Parsing {min(len(recent_ptrs), 35)} House PTR filings...")

        for ptr in recent_ptrs[:35]:
            time.sleep(0.35)
            try:
                pdf_resp = requests.get(ptr["pdf_url"], headers=headers, timeout=20)
                if pdf_resp.status_code != 200:
                    continue
                with pdfplumber.open(io.BytesIO(pdf_resp.content)) as pdf:
                    full_text = "\n".join((p.extract_text() or "") for p in pdf.pages)

                lines = full_text.splitlines()
                tx_types_seen = set()
                parsed_rows = []
                for line in lines:
                    ticker_match = TICKER_RE.search(line)
                    amount_match = AMOUNT_RE.search(line)
                    if not (ticker_match and amount_match):
                        continue
                    ticker = ticker_match.group(1)
                    if re.search(r"\bS\s*\(partial\)", line, re.I):
                        tx_type = "Sale (Partial)"
                    elif re.search(r"\bS\b", line):
                        tx_type = "Sale"
                    elif re.search(r"\bE\b", line):
                        tx_type = "Exchange"
                    elif re.search(r"\bP\b", line):
                        tx_type = "Purchase"
                    else:
                        continue

                    tx_types_seen.add("Sale" if "Sale" in tx_type else tx_type)
                    dates_found = DATE_RE.findall(line)
                    trade_date = ptr["disclosure_date"]
                    if dates_found:
                        try:
                            trade_date = datetime.datetime.strptime(dates_found[0], "%m/%d/%Y").date().isoformat()
                        except ValueError:
                            pass

                    owner = "Spouse" if line.strip().startswith("SP") else ("Joint" if line.strip().startswith("JT") else "Self")
                    parsed_rows.append(
                        {
                            "member": ptr["member"],
                            "chamber": "House",
                            "state": ptr["state"],
                            "ticker": ticker,
                            "tx_type": tx_type,
                            "amount_range": amount_match.group(0),
                            "owner": owner,
                            "trade_date": trade_date,
                            "disclosure_date": ptr["disclosure_date"],
                            "filing_url": ptr["pdf_url"],
                            "source": "House Clerk Direct XML/PDF",
                        }
                    )
                for row in parsed_rows:
                    row["same_day_both_sides"] = ("Purchase" in tx_types_seen and "Sale" in tx_types_seen)
                    trades.append(row)
            except Exception as exc:
                print(f"[WARN] Failed parsing House PDF {ptr['doc_id']}: {exc}")

    except Exception as exc:
        print(f"[WARN] House Clerk scraping error: {exc}")

    return trades


# ---------------------------------------------------------------------------
# Module 1B: Direct U.S. Senate eFD Scraper (efdsearch.senate.gov)
# ---------------------------------------------------------------------------
def scrape_senate_efd_ptrs(lookback_days: int = CONGRESS_LOOKBACK_DAYS) -> list:
    """Queries Senate eFD electronic PTR disclosures."""
    trades = []
    cutoff = TODAY - datetime.timedelta(days=lookback_days)
    session = requests.Session()
    session.headers.update({"User-Agent": SEC_USER_AGENT})

    try:
        home_url = "https://efdsearch.senate.gov/search/home/"
        r = session.get(home_url, timeout=20)
        if r.status_code != 200:
            return trades

        soup = BeautifulSoup(r.text, "lxml")
        csrf = soup.find("input", {"name": "csrfmiddlewaretoken"})
        if not csrf:
            return trades

        session.post(
            home_url,
            data={"prohibition_agreement": "1", "csrfmiddlewaretoken": csrf["value"]},
            headers={"Referer": home_url},
            timeout=20,
        )

        data_url = "https://efdsearch.senate.gov/search/report/data/"
        csrf_cookie = session.cookies.get("csrftoken", csrf["value"])
        payload = {
            "draw": "1",
            "start": "0",
            "length": "30",
            "report_types": "[11]",
            "filer_types": "[1]",
            "submitted_start_date": cutoff.strftime("%m/%d/%Y 00:00:00"),
            "submitted_end_date": TODAY.strftime("%m/%d/%Y 23:59:59"),
            "candidate_state": "",
            "senator_state": "",
            "office_id": "",
            "first_name": "",
            "last_name": "",
        }
        dr = session.post(
            data_url,
            data=payload,
            headers={
                "Referer": "https://efdsearch.senate.gov/search/",
                "X-CSRFToken": csrf_cookie,
                "X-Requested-With": "XMLHttpRequest",
            },
            timeout=25,
        )
        if dr.status_code != 200:
            return trades

        rows = dr.json().get("data", [])
        print(f"[INFO] Found {len(rows)} Senate PTR filings.")

        for row in rows[:25]:
            first, last, _, link_html, filed_date_str = row[0], row[1], row[2], row[3], row[4]
            link_soup = BeautifulSoup(link_html, "lxml")
            a_tag = link_soup.find("a")
            if not a_tag or "/ptr/" not in a_tag.get("href", ""):
                continue

            ptr_url = "https://efdsearch.senate.gov" + a_tag["href"]
            time.sleep(0.35)
            pr = session.get(ptr_url, timeout=20)
            if pr.status_code != 200:
                continue

            psoup = BeautifulSoup(pr.text, "lxml")
            table = psoup.find("table")
            if not table:
                continue

            try:
                disc_date = datetime.datetime.strptime(filed_date_str.strip(), "%m/%d/%Y").date().isoformat()
            except ValueError:
                disc_date = TODAY.isoformat()

            tx_types_seen = set()
            parsed = []
            for tr in table.find_all("tr")[1:]:
                cols = [td.get_text(" ", strip=True) for td in tr.find_all("td")]
                if len(cols) < 8:
                    continue
                t_date_raw, owner, ticker, _, _, tx_type_raw, amount_range = (
                    cols[1], cols[2], cols[3], cols[4], cols[5], cols[6], cols[7]
                )
                ticker = ticker.strip().upper()
                if not ticker or ticker == "--" or len(ticker) > 5:
                    continue
                low = tx_type_raw.lower()
                if "sale" in low:
                    tx_type = tx_type_raw.strip()
                elif "exchange" in low:
                    tx_type = "Exchange"
                elif "purchase" in low:
                    tx_type = "Purchase"
                else:
                    continue
                tx_types_seen.add("Sale" if "sale" in low else tx_type)
                try:
                    t_date = datetime.datetime.strptime(t_date_raw, "%m/%d/%Y").date().isoformat()
                except ValueError:
                    t_date = disc_date

                parsed.append(
                    {
                        "member": f"{first} {last}".strip(),
                        "chamber": "Senate",
                        "state": "",
                        "ticker": ticker,
                        "tx_type": tx_type,
                        "amount_range": amount_range,
                        "owner": owner,
                        "trade_date": t_date,
                        "disclosure_date": disc_date,
                        "filing_url": ptr_url,
                        "source": "Senate eFD Direct HTML",
                    }
                )
            for item in parsed:
                item["same_day_both_sides"] = ("Purchase" in tx_types_seen and "Sale" in tx_types_seen)
                trades.append(item)

    except Exception as exc:
        print(f"[WARN] Senate eFD scraping error: {exc}")

    return trades


# ---------------------------------------------------------------------------
# Module 2: Direct SEC EDGAR Form 4 Scraper (Direct Personal Code P Only)
# ---------------------------------------------------------------------------
def scrape_sec_form4_direct_p(max_filings: int = 40) -> tuple:
    qualified = []
    rejected = []
    headers = {"User-Agent": SEC_USER_AGENT, "Accept-Encoding": "gzip, deflate"}
    feed_url = (
        "https://www.sec.gov/cgi-bin/browse-edgar"
        "?action=getcurrent&CIK=&type=4&company=&dateb=&owner=only&start=0&count=60&output=atom"
    )
    print("[INFO] Fetching SEC EDGAR Form 4 feed...")

    try:
        resp = requests.get(feed_url, headers=headers, timeout=25)
        if resp.status_code != 200:
            return qualified, rejected

        root = ET.fromstring(resp.content)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        entries = root.findall("atom:entry", ns)

        for entry in entries[:max_filings]:
            link_el = entry.find("atom:link", ns)
            if link_el is None:
                continue
            index_url = link_el.attrib.get("href", "")
            if not index_url:
                continue

            time.sleep(0.15)
            idx_resp = requests.get(index_url, headers=headers, timeout=15)
            if idx_resp.status_code != 200:
                continue

            soup = BeautifulSoup(idx_resp.text, "lxml")
            xml_href = None
            for a in soup.find_all("a", href=True):
                href = a["href"]
                if href.endswith(".xml") and "xslF345" not in href:
                    xml_href = "https://www.sec.gov" + href if href.startswith("/") else href
                    break
            if not xml_href:
                continue

            time.sleep(0.15)
            xml_resp = requests.get(xml_href, headers=headers, timeout=15)
            if xml_resp.status_code != 200:
                continue

            try:
                f4 = ET.fromstring(xml_resp.content)
            except ET.ParseError:
                continue

            ticker = (f4.findtext(".//issuerTradingSymbol") or "").strip().upper()
            company = (f4.findtext(".//issuerName") or ticker).strip()
            insider_name = (f4.findtext(".//rptOwnerName") or "Unknown Insider").strip()
            insider_role = (f4.findtext(".//officerTitle") or "").strip() or (
                "10% Owner" if (f4.findtext(".//isTenPercentOwner") or "") == "1" else "Director / Insider"
            )

            if not ticker or ticker == "NONE":
                continue

            for tx in f4.findall(".//nonDerivativeTransaction"):
                code = (tx.findtext(".//transactionCoding/transactionCode") or "").strip().upper()
                ownership = (tx.findtext(".//ownershipNature/directOrIndirectOwnership/value") or "").strip().upper()
                t_date = (tx.findtext(".//transactionDate/value") or TODAY.isoformat()).strip()

                if code != "P":
                    continue

                try:
                    shares = float(tx.findtext(".//transactionAmounts/transactionShares/value") or 0)
                    price = float(tx.findtext(".//transactionAmounts/transactionPricePerShare/value") or 0)
                    post_shares = float(tx.findtext(".//postTransactionAmounts/sharesOwnedFollowingTransaction/value") or 0)
                except ValueError:
                    continue

                trade_value = round(shares * price, 2)
                if trade_value < MIN_INSIDER_USD:
                    continue

                if ownership != "D":
                    rejected.append(
                        {
                            "ticker": ticker,
                            "insider": insider_name,
                            "reason": f"REJECTED: Indirect ownership ({ownership}) on ${trade_value:,.0f} purchase.",
                            "date": t_date,
                        }
                    )
                    continue

                pre_shares = max(post_shares - shares, 0.0)
                pos_inc_pct = round((shares / pre_shares) * 100.0, 1) if pre_shares > 0 else 100.0
                if pos_inc_pct <= MIN_POSITION_INCREASE_PCT:
                    rejected.append(
                        {
                            "ticker": ticker,
                            "insider": insider_name,
                            "reason": f"REJECTED: Position increase {pos_inc_pct}% (requires >{MIN_POSITION_INCREASE_PCT}%).",
                            "date": t_date,
                        }
                    )
                    continue

                metrics = fetch_stock_metrics(ticker, t_date)
                red_pct = metrics.get("net_share_reduction_yoy_pct")
                if red_pct is None or red_pct < MIN_SHARE_REDUCTION_PCT:
                    rejected.append(
                        {
                            "ticker": ticker,
                            "insider": insider_name,
                            "reason": f"REJECTED: Net share count change {red_pct if red_pct is not None else 'N/A'}% YoY (requires >= {MIN_SHARE_REDUCTION_PCT}%).",
                            "date": t_date,
                        }
                    )
                    continue

                qualified.append(
                    {
                        "id": f"SEC-{ticker}-{t_date}-{int(trade_value)}",
                        "ticker": ticker,
                        "company": metrics["company"] or company,
                        "sector": "Biotech" if metrics["is_biotech"] else metrics["sector"],
                        "is_biotech": metrics["is_biotech"],
                        "insider_name": insider_name,
                        "insider_role": insider_role,
                        "tx_code": "P (Direct Personal)",
                        "trade_date": t_date,
                        "filing_date": TODAY.isoformat(),
                        "trade_value_usd": trade_value,
                        "purchase_price": round(price, 2),
                        "current_price": metrics["current_price"] or round(price, 2),
                        "pct_change": round(((metrics["current_price"] - price) / price) * 100.0, 2) if (metrics["current_price"] and price) else 0.0,
                        "sparkline": metrics["sparkline"],
                        "purchase_idx": metrics["purchase_idx"],
                        "position_increase_pct": pos_inc_pct,
                        "net_share_reduction_yoy_pct": red_pct,
                        "materiality_note": f"${trade_value:,.0f} direct personal cash purchase (+{pos_inc_pct}% position).",
                        "sec_url": index_url,
                    }
                )
    except Exception as exc:
        print(f"[WARN] SEC Form 4 scraping error: {exc}")

    return qualified, rejected


# ---------------------------------------------------------------------------
# Module 3: Targeted Exit-Alert Scanner for Imitated Positions (Tab 3)
# ---------------------------------------------------------------------------
def scan_sec_edgar_insider_exits(ticker: str, insider_name: str, entry_date: str) -> list:
    """
    Directly queries SEC EDGAR Submissions API for the specific issuer CIK so we never
    miss a sale/unloading by the imitated insider in that stock.
    Flags Form 4 dispositions (flag 'D') with codes S, D, G, J, K, U on or after entry_date.
    """
    exits = []
    cik = get_cik_for_ticker(ticker)
    if not cik:
        print(f"[WARN] Could not resolve SEC CIK for imitated ticker {ticker}")
        return exits

    headers = {"User-Agent": SEC_USER_AGENT, "Accept-Encoding": "gzip, deflate"}
    sub_url = f"https://data.sec.gov/submissions/CIK{cik}.json"
    try:
        time.sleep(0.15)
        r = requests.get(sub_url, headers=headers, timeout=20)
        if r.status_code != 200:
            return exits
        recent = r.json().get("filings", {}).get("recent", {})
        forms = recent.get("form", [])
        dates = recent.get("filingDate", [])
        accessions = recent.get("accessionNumber", [])
        primary_docs = recent.get("primaryDocument", [])

        cik_num = str(int(cik))
        checked = 0
        for form, fdate, acc, pdoc in zip(forms, dates, accessions, primary_docs):
            if form not in ("4", "4/A"):
                continue
            if fdate < entry_date:
                break  # Recent filings are reverse chronological
            if checked >= 25:
                break
            checked += 1

            acc_clean = acc.replace("-", "")
            # Strip XSL prefix if present to fetch raw XML
            raw_doc = pdoc.split("/")[-1]
            xml_url = f"https://www.sec.gov/Archives/edgar/data/{cik_num}/{acc_clean}/{raw_doc}"
            filing_page = f"https://www.sec.gov/Archives/edgar/data/{cik_num}/{acc_clean}/{acc}-index.htm"

            time.sleep(0.15)
            xr = requests.get(xml_url, headers=headers, timeout=15)
            if xr.status_code != 200:
                continue
            try:
                f4 = ET.fromstring(xr.content)
            except ET.ParseError:
                continue

            owner_name = (f4.findtext(".//rptOwnerName") or "").strip()
            if not names_match(insider_name, owner_name):
                continue

            for tx in f4.findall(".//nonDerivativeTransaction") + f4.findall(".//derivativeTransaction"):
                code = (tx.findtext(".//transactionCoding/transactionCode") or "").strip().upper()
                ad_flag = (tx.findtext(".//transactionAmounts/transactionAcquiredDisposedCode/value") or "").strip().upper()
                t_date = (tx.findtext(".//transactionDate/value") or fdate).strip()

                if t_date < entry_date:
                    continue
                if ad_flag == "D" and code in UNLOAD_FORM4_CODES:
                    shares = float(tx.findtext(".//transactionAmounts/transactionShares/value") or 0)
                    price = float(tx.findtext(".//transactionAmounts/transactionPricePerShare/value") or 0)
                    post_shares = float(tx.findtext(".//postTransactionAmounts/sharesOwnedFollowingTransaction/value") or 0)
                    val = round(shares * price, 2)
                    exits.append(
                        {
                            "event_type": f"SEC Form 4 Code {code} ({UNLOAD_FORM4_CODES[code]})",
                            "tx_date": t_date,
                            "disclosure_date": fdate,
                            "shares_unloaded": int(shares),
                            "price": round(price, 2) if price else None,
                            "value_usd": val if val > 0 else None,
                            "remaining_shares": int(post_shares),
                            "detail": f"{owner_name} unloaded {int(shares):,} shares via Code {code} ({UNLOAD_FORM4_CODES[code]}). Remaining: {int(post_shares):,} shares.",
                            "filing_url": filing_page,
                        }
                    )
    except Exception as exc:
        print(f"[WARN] SEC exit scan error for {ticker}/{insider_name}: {exc}")

    return exits


def evaluate_imitated_positions(imitated_list: list, all_congress_raw: list) -> list:
    """Evaluates every user-defined imitated position for high-priority red exit alerts."""
    results = []
    for pos in imitated_list:
        ticker = pos["ticker"].upper().strip()
        trader_name = pos["trader_name"].strip()
        trader_type = pos.get("trader_type", "politician").lower()
        entry_date = pos.get("entry_date", (TODAY - datetime.timedelta(days=30)).isoformat())

        metrics = fetch_stock_metrics(ticker, entry_date)
        entry_price = pos.get("entry_price") or metrics["purchase_price"]
        curr_price = metrics["current_price"] or entry_price
        pct_change = round(((curr_price - entry_price) / entry_price) * 100.0, 2) if (entry_price and curr_price) else 0.0

        exit_events = []
        if trader_type == "politician":
            for raw in all_congress_raw:
                if raw["ticker"].upper() != ticker:
                    continue
                if not names_match(trader_name, raw["member"]):
                    continue
                is_unload = any(k in raw["tx_type"].lower() for k in ["sale", "exchange", "dispose"])
                if is_unload and (raw["trade_date"] >= entry_date or raw["disclosure_date"] >= entry_date):
                    exit_events.append(
                        {
                            "event_type": f"Congressional {raw['tx_type']}",
                            "tx_date": raw["trade_date"],
                            "disclosure_date": raw["disclosure_date"],
                            "amount_range": raw["amount_range"],
                            "detail": f"{raw['member']} ({raw['chamber']}) disclosed {raw['tx_type']} of {ticker} ({raw['amount_range']}, {raw['owner']}) on {raw['disclosure_date']}.",
                            "filing_url": raw["filing_url"],
                        }
                    )
        else:
            exit_events = scan_sec_edgar_insider_exits(ticker, trader_name, entry_date)

        results.append(
            {
                "id": pos.get("id", f"IMIT-{ticker}"),
                "trader_name": trader_name,
                "trader_type": trader_type,
                "ticker": ticker,
                "company": metrics["company"],
                "entry_date": entry_date,
                "entry_price": entry_price,
                "current_price": curr_price,
                "pct_change": pct_change,
                "sparkline": metrics["sparkline"],
                "purchase_idx": metrics["purchase_idx"],
                "notes": pos.get("notes", ""),
                "status": "RED_ALERT" if exit_events else "HOLDING",
                "last_scanned_utc": NOW_UTC.strftime("%Y-%m-%dT%H:%M:%SZ"),
                "exit_events": exit_events,
            }
        )

    # Put RED_ALERT positions at the very top
    results.sort(key=lambda x: (x["status"] != "RED_ALERT", x["ticker"]))
    return results


# ---------------------------------------------------------------------------
# Tab 1 Screening Engine
# ---------------------------------------------------------------------------
def evaluate_congress_trades(raw_trades: list, profiles: dict, sp500_1y: float) -> tuple:
    qualified = []
    quarantined = []
    quarantine_set = {m.lower() for m in profiles.get("same_day_quarantine_members", [])}
    trump_tickers = set(profiles.get("trump_mirror_tickers", []))
    committee_kw = profiles.get("committee_sector_keywords", {})
    member_db = profiles.get("members", {})

    for row in raw_trades:
        if row["disclosure_date"] < CONGRESS_CUTOFF.isoformat():
            continue  # Strictly 14-day window for Tab 1 discovery
        member_name = row["member"]
        if "trump" in member_name.lower():
            continue

        if row.get("same_day_both_sides") or member_name.lower() in quarantine_set:
            quarantined.append(
                {
                    "member": member_name,
                    "reason": "Excluded: Reported purchases and sales on the same day.",
                    "last_checked": TODAY.isoformat(),
                }
            )
            continue

        prof = member_db.get(member_name)
        if not prof:
            continue

        ret_1y = prof["return_1y_pct"]
        delay_1y = prof["delay_adjusted_1y_pct"]
        lag_gap = round(abs(ret_1y - delay_1y), 2)

        if ret_1y <= sp500_1y or lag_gap > 10.0:
            continue
        if prof["portfolio_size_m"] < 1.0 and not prof.get("unique_small_portfolio", False):
            continue

        metrics = fetch_stock_metrics(row["ticker"], row["trade_date"])

        overlap = False
        overlap_detail = "No direct committee overlap flagged."
        search_blob = f"{row['ticker']} {metrics['company']} {metrics['sector']} {metrics['industry']}".lower()
        for comm in prof.get("committees", []):
            for comm_key, kws in committee_kw.items():
                if comm_key.lower() in comm.lower():
                    if any(k.lower() in search_blob for k in kws):
                        overlap = True
                        overlap_detail = f"{comm} — Direct sector/ticker overlap with {metrics['company']} ({metrics['sector']})."
                        break

        try:
            d1 = datetime.date.fromisoformat(row["trade_date"])
            d2 = datetime.date.fromisoformat(row["disclosure_date"])
            lag_days = max((d2 - d1).days, 0)
        except Exception:
            lag_days = 0

        mirrors_trump = row["ticker"] in trump_tickers
        rec_id = f"CONG-{row['chamber'][:1]}-{row['ticker']}-{row['trade_date']}-{member_name.split()[-1]}"

        qualified.append(
            {
                "id": rec_id,
                "member": member_name,
                "chamber": row["chamber"],
                "party": prof.get("party", ""),
                "state": row.get("state") or prof.get("state", ""),
                "ticker": row["ticker"],
                "company": metrics["company"],
                "tx_type": row["tx_type"],
                "amount_range": row["amount_range"],
                "owner": row["owner"],
                "trade_date": row["trade_date"],
                "disclosure_date": row["disclosure_date"],
                "lag_days": lag_days,
                "purchase_price": metrics["purchase_price"],
                "current_price": metrics["current_price"],
                "pct_change": metrics["pct_change"],
                "sparkline": metrics["sparkline"],
                "purchase_idx": metrics["purchase_idx"],
                "return_1y_pct": ret_1y,
                "delay_adjusted_1y_pct": delay_1y,
                "lag_gap_pct": lag_gap,
                "portfolio_size_m": prof["portfolio_size_m"],
                "unique_small_portfolio": prof.get("unique_small_portfolio", False),
                "committee_overlap": overlap,
                "committee_detail": overlap_detail,
                "legislative_links": [
                    {"label": "Recent Votes & Committee Actions (Congress.gov)", "url": prof["congress_url"]},
                    {"label": "Official PTR Filing", "url": row["filing_url"]},
                ],
                "mirrors_trump": mirrors_trump,
                "trump_context": "Mirrors active Trump administration / portfolio sector exposure." if mirrors_trump else "",
                "source": row["source"],
            }
        )

    qualified.sort(key=lambda x: (not x["committee_overlap"], x["disclosure_date"]), reverse=False)
    return qualified, quarantined


# ---------------------------------------------------------------------------
# Gmail HTML Table Digest Builder & Sender (with Top-of-Email Red Exit Alert)
# ---------------------------------------------------------------------------
def build_html_email(data: dict) -> tuple:
    red_alerts = [p for p in data.get("imitated_positions", []) if p.get("status") == "RED_ALERT"]
    urgent_block = ""
    if red_alerts:
        alert_rows = ""
        for p in red_alerts:
            ev = p["exit_events"][0]
            alert_rows += f"""
            <tr style="border-bottom:1px solid #7f1d1d;background:#450a0a;">
              <td style="padding:10px;color:#fecaca;"><b>🚨 {p['ticker']}</b><br><span style="font-size:11px;">Imitating: {p['trader_name']} ({p['trader_type'].title()})</span></td>
              <td style="padding:10px;color:#fecaca;">${p['entry_price']} → <b>${p['current_price']}</b> ({p['pct_change']:+.2f}%)</td>
              <td style="padding:10px;color:#ffffff;font-size:12px;"><b>{ev['event_type']}</b> on {ev['tx_date']}<br>{ev['detail']}<br><a href="{ev['filing_url']}" style="color:#fca5a5;">View Official Filing ↗</a></td>
            </tr>"""
        urgent_block = f"""
        <div style="background:#7f1d1d;border:2px solid #ef4444;border-radius:8px;padding:14px;margin-bottom:22px;">
          <h3 style="margin:0 0 8px 0;color:#ffffff;">🚨 HIGH PRIORITY EXIT ALERT — {len(red_alerts)} Imitated Trader(s) Unloaded Position</h3>
          <table style="width:100%;border-collapse:collapse;font-size:13px;">
            <thead>
              <tr style="background:#450a0a;text-align:left;color:#fca5a5;">
                <th style="padding:8px;">Position</th>
                <th style="padding:8px;">Entry → Current</th>
                <th style="padding:8px;">Exit / Unload Event</th>
              </tr>
            </thead>
            <tbody>{alert_rows}</tbody>
          </table>
        </div>"""

    cong_rows = ""
    for r in data["congress_trades"]:
        pct = r.get("pct_change") or 0.0
        pct_color = "#10b981" if pct >= 0 else "#ef4444"
        badge = "<b>[COMMITTEE OVERLAP]</b> " if r.get("committee_overlap") else ""
        trump = " | <i>Mirrors Trump</i>" if r.get("mirrors_trump") else ""
        links = " · ".join(f'<a href="{l["url"]}" style="color:#38bdf8;">{l["label"]}</a>' for l in r.get("legislative_links", []))
        cong_rows += f"""
        <tr style="border-bottom:1px solid #334155;">
          <td style="padding:8px;"><b>{r['member']}</b> ({r['party']}-{r['state']})<br><span style="font-size:11px;color:#94a3b8;">1Y: +{r['return_1y_pct']}% | Lag Gap: {r['lag_gap_pct']}%</span></td>
          <td style="padding:8px;"><b>{r['ticker']}</b> ({r['tx_type']})<br><span style="font-size:11px;color:#94a3b8;">{r['amount_range']}</span></td>
          <td style="padding:8px;">${r['purchase_price'] or 'N/A'} → <b>${r['current_price'] or 'N/A'}</b><br><span style="color:{pct_color};font-weight:bold;">{pct:+.2f}%</span></td>
          <td style="padding:8px;font-size:12px;">{badge}{r['committee_detail']}{trump}<br>{links}</td>
        </tr>"""

    ins_rows = ""
    for r in data["insider_trades"]:
        pct = r.get("pct_change") or 0.0
        pct_color = "#10b981" if pct >= 0 else "#ef4444"
        bio = "🧬 Biotech" if r.get("is_biotech") else r.get("sector", "")
        ins_rows += f"""
        <tr style="border-bottom:1px solid #334155;">
          <td style="padding:8px;"><b>{r['ticker']}</b> ({bio})<br><span style="font-size:11px;color:#94a3b8;">{r['company']}</span></td>
          <td style="padding:8px;"><b>{r['insider_name']}</b><br><span style="font-size:11px;color:#94a3b8;">{r['insider_role']}</span></td>
          <td style="padding:8px;"><b>${r['trade_value_usd']:,.0f}</b><br><span style="font-size:11px;color:#10b981;">+{r['position_increase_pct']}% Pos | -{r['net_share_reduction_yoy_pct']}% Shares/Yr</span></td>
          <td style="padding:8px;">${r['purchase_price']} → <b>${r['current_price']}</b><br><span style="color:{pct_color};font-weight:bold;">{pct:+.2f}%</span> | <a href="{r['sec_url']}" style="color:#38bdf8;">SEC Form 4</a></td>
        </tr>"""

    subject = (
        f"[URGENT EXIT ALERT] CapitolPulse ({TODAY.isoformat()}) — {len(red_alerts)} Imitated Trader(s) Sold!"
        if red_alerts
        else f"CapitolPulse Daily Digest ({TODAY.isoformat()}) — Congressional & Form 4 Alpha"
    )

    html = f"""
    <html>
    <body style="font-family:Arial,sans-serif;background:#0f172a;color:#e2e8f0;padding:20px;">
      <div style="max-width:860px;margin:0 auto;background:#1e293b;border-radius:10px;padding:20px;border:1px solid #334155;">
        <h2 style="margin-top:0;color:#38bdf8;">CapitolPulse Daily Intelligence Digest — {TODAY.isoformat()}</h2>
        <p style="font-size:13px;color:#94a3b8;">
          S&amp;P 500 1Y Benchmark: <b>+{data['sp500_1y_return_pct']}%</b> |
          Imitated Positions Monitored: <b>{len(data.get('imitated_positions', []))}</b> |
          Active Exit Alerts: <b style="color:{'#ef4444' if red_alerts else '#10b981'};">{len(red_alerts)}</b>
        </p>

        {urgent_block}

        <h3 style="color:#f8fafc;border-bottom:1px solid #334155;padding-bottom:6px;">Tab 1: Congressional Alpha Database ({len(data['congress_trades'])} Active Records)</h3>
        <table style="width:100%;border-collapse:collapse;font-size:13px;margin-bottom:24px;">
          <thead>
            <tr style="background:#0f172a;text-align:left;color:#94a3b8;">
              <th style="padding:8px;">Lawmaker</th>
              <th style="padding:8px;">Trade</th>
              <th style="padding:8px;">Entry → Current</th>
              <th style="padding:8px;">Committee Overlap &amp; Legislative Links</th>
            </tr>
          </thead>
          <tbody>{cong_rows or '<tr><td colspan="4" style="padding:10px;color:#94a3b8;">No new qualifying filings in the last 14 days.</td></tr>'}</tbody>
        </table>

        <h3 style="color:#f8fafc;border-bottom:1px solid #334155;padding-bottom:6px;">Tab 2: Corporate Owner Purchases — SEC Form 4 Direct Code P ({len(data['insider_trades'])} Active Records)</h3>
        <table style="width:100%;border-collapse:collapse;font-size:13px;">
          <thead>
            <tr style="background:#0f172a;text-align:left;color:#94a3b8;">
              <th style="padding:8px;">Ticker &amp; Sector</th>
              <th style="padding:8px;">Insider</th>
              <th style="padding:8px;">Value &amp; Buyback</th>
              <th style="padding:8px;">Entry → Current &amp; Filing</th>
            </tr>
          </thead>
          <tbody>{ins_rows or '<tr><td colspan="4" style="padding:10px;color:#94a3b8;">No new Form 4 Direct Code P buys passed all filters today.</td></tr>'}</tbody>
        </table>
      </div>
    </body>
    </html>
    """
    return subject, html


def send_gmail_digest(subject: str, html_body: str):
    if not SMTP_EMAIL or not SMTP_APP_PASSWORD:
        print("[WARN] SMTP_EMAIL or SMTP_APP_PASSWORD not set. Skipping Gmail delivery.")
        return

    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = SMTP_EMAIL
    msg["To"] = RECIPIENT_EMAIL
    msg.attach(MIMEText(html_body, "html"))

    with smtplib.SMTP_SSL("smtp.gmail.com", 465) as server:
        server.login(SMTP_EMAIL, SMTP_APP_PASSWORD)
        server.sendmail(SMTP_EMAIL, [RECIPIENT_EMAIL], msg.as_string())
    print(f"[INFO] Gmail digest sent successfully to {RECIPIENT_EMAIL} (Subject: {subject}).")


# ---------------------------------------------------------------------------
# Main Execution Pipeline
# ---------------------------------------------------------------------------
def main():
    existing = json.loads(DATA_FILE.read_text(encoding="utf-8")) if DATA_FILE.exists() else {}
    profiles = json.loads(PROFILES_FILE.read_text(encoding="utf-8"))
    imitated_watchlist = json.loads(IMITATED_FILE.read_text(encoding="utf-8")) if IMITATED_FILE.exists() else []

    sp500_1y = get_sp500_1y_return()
    print(f"[INFO] Live S&P 500 1Y Return: {sp500_1y}%")

    # Identify imitated politicians so we scan their PTRs across a wider window if needed
    imitated_politicians = [p["trader_name"] for p in imitated_watchlist if p.get("trader_type", "politician") == "politician"]

    # 1. Scrape House & Senate PTRs
    house_raw = scrape_house_clerk_ptrs(TODAY.year, CONGRESS_LOOKBACK_DAYS, target_members=imitated_politicians)
    senate_raw = scrape_senate_efd_ptrs(lookback_days=max(CONGRESS_LOOKBACK_DAYS, 45) if imitated_politicians else CONGRESS_LOOKBACK_DAYS)
    all_congress_raw = house_raw + senate_raw

    new_cong, new_quarantine = evaluate_congress_trades(all_congress_raw, profiles, sp500_1y)

    existing_cong = {r["id"]: r for r in existing.get("congress_trades", []) if r.get("disclosure_date", "") >= CONGRESS_CUTOFF.isoformat()}
    added_cong = 0
    for r in new_cong:
        if r["id"] not in existing_cong:
            added_cong += 1
        existing_cong[r["id"]] = r

    merged_cong = list(existing_cong.values())
    for r in merged_cong:
        m = fetch_stock_metrics(r["ticker"], r["trade_date"])
        if m["current_price"]:
            r["current_price"] = m["current_price"]
            if r.get("purchase_price"):
                r["pct_change"] = round(((m["current_price"] - r["purchase_price"]) / r["purchase_price"]) * 100.0, 2)
            if m["sparkline"]:
                r["sparkline"] = m["sparkline"]
                r["purchase_idx"] = m["purchase_idx"]
    merged_cong.sort(key=lambda x: (not x.get("committee_overlap", False), x.get("disclosure_date", "")), reverse=False)

    # 2. Scrape SEC Form 4 Direct Code P Purchases
    new_insiders, new_rejected = scrape_sec_form4_direct_p(max_filings=40)
    existing_ins = {r["id"]: r for r in existing.get("insider_trades", []) if r.get("trade_date", "") >= INSIDER_CUTOFF.isoformat()}
    added_ins = 0
    for r in new_insiders:
        if r["id"] not in existing_ins:
            added_ins += 1
        existing_ins[r["id"]] = r
    merged_ins = sorted(existing_ins.values(), key=lambda x: (not x.get("is_biotech", False), -x.get("trade_value_usd", 0)))

    # 3. Scan Imitated Positions for Urgent Red Exit Alerts (Runs EVERY time)
    evaluated_imitated = evaluate_imitated_positions(imitated_watchlist, all_congress_raw)
    exit_alerts_count = sum(1 for p in evaluated_imitated if p["status"] == "RED_ALERT")
    print(f"[INFO] Imitated Position Exit Scan complete: {len(evaluated_imitated)} monitored, {exit_alerts_count} RED ALERTS.")

    # 4. Update Changelog
    changelog = existing.get("changelog", [])
    changelog.insert(
        0,
        {
            "timestamp": NOW_UTC.strftime("%Y-%m-%dT%H:%M:%SZ"),
            "action": "EXIT_ALERT" if exit_alerts_count else "SCHEDULED_RUN",
            "summary": (
                f"Scanned House/Senate & SEC Form 4. Added {added_cong} Congressional, {added_ins} Insider Code P. "
                f"Imitated Exit Scanner: {len(evaluated_imitated)} checked, {exit_alerts_count} HIGH-PRIORITY RED ALERTS."
            ),
        },
    )

    updated_data = {
        "last_updated_utc": NOW_UTC.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "scan_window_days_congress": CONGRESS_LOOKBACK_DAYS,
        "scan_window_days_insider": INSIDER_LOOKBACK_DAYS,
        "sp500_1y_return_pct": sp500_1y,
        "exit_alerts_count": exit_alerts_count,
        "congress_trades": merged_cong,
        "quarantined_congress": new_quarantine or existing.get("quarantined_congress", []),
        "insider_trades": merged_ins,
        "rejected_insiders": (new_rejected + existing.get("rejected_insiders", []))[:25],
        "imitated_positions": evaluated_imitated,
        "changelog": changelog[:30],
    }

    DATA_FILE.write_text(json.dumps(updated_data, indent=2), encoding="utf-8")
    print(f"[INFO] Wrote updated database to {DATA_FILE}")

    # 5. Send Gmail HTML Digest
    subject, html_email = build_html_email(updated_data)
    send_gmail_digest(subject, html_email)


if __name__ == "__main__":
    main()
