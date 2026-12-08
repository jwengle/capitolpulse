# CapitolPulse v4 — Congressional, SEC Form 4 & Imitated Position Exit-Alert Tracker

A zero-cost, self-updating web dashboard and daily Gmail digest powered by **GitHub Actions** + **GitHub Pages**, pulling directly from official U.S. government sources:

- **Tab 1 — Congressional Alpha (14-Day Scan):** Direct scraping of U.S. House Clerk (`disclosures-clerk.house.gov`) & Senate eFD (`efdsearch.senate.gov`).
- **Tab 2 — Corporate Owner Purchases (Direct Code P):** Direct SEC EDGAR Form 4 XML (`>$1M`, `>10%` position increase, `>=2%` YoY share reduction, Biotech priority).
- **Tab 3 — Imitated Positions & Urgent Red Exit Alerts:** Scans `imitated_positions.json` on **every run** for any disclosed sale or unloading by the politician (House/Senate `Sale`, `Sale (Partial)`, `Exchange`) or corporate insider (targeted SEC EDGAR CIK Form 4 disposition codes `S`, `D`, `G`, `J`, `K`, `U`). Triggers a **HIGH PRIORITY RED ALERT** banner in the dashboard and elevates the daily Gmail subject to `[URGENT EXIT ALERT]`.

## Managing Your Imitated Positions (Tab 3)
1. In the live dashboard, add positions using the **Tab 3 form** or click **+ Imitate** on any row in Tab 1 or Tab 2.
2. Click **Download imitated_positions.json** and upload/commit it to your GitHub repository root (or edit `imitated_positions.json` directly in GitHub's web editor).
3. Every scheduled or manual run of `agent.py` automatically checks every entry in `imitated_positions.json` for exits.

## GitHub Secrets Setup
Under **Settings → Secrets and variables → Actions**, add:
- `SMTP_EMAIL` — Your Gmail sender address
- `SMTP_APP_PASSWORD` — 16-character Gmail App Password (requires 2-Step Verification)
- `RECIPIENT_EMAIL` — `engle.jonathan@gmail.com`
- `SEC_USER_AGENT` — `CapitolPulseResearch engle.jonathan@gmail.com`
