# Cryptographic Timestamp Proof — paper_residual-category-conjecture-grassmannians (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_residual-category-conjecture-grassmannians (v3)`
- **Proof Package Generated:** `2026-12-23 16:31:56 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `00b6503df80e97e9b173e35e31564ed9efe77ca041413dc2c011d1f986a47570`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 16:31:55 UTC** (signed by DigiCert, serial `0xF8001B7593E0C3A7863E82A60658EA5F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `residual_category_conjecture_grassmannians_v3_frozen.pdf` | 742,058 | `5d579b0d1ad5941f7f84eff8eec50a77c39353aa698f46e9a78c825ea93517ef` |
| `residual_category_conjecture_grassmannians_v3_source.zip` | 28,308 | `7a0ba817e847ce4b8088190a497e99c25a059aee11543b4879ae713f8c0d830c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `00b6503df80e97e9b173e35e31564ed9efe77ca041413dc2c011d1f986a47570`) at **`2026-12-23 16:31:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `residual_category_conjecture_grassmannians_v3_frozen.pdf.tsr` certifies `residual_category_conjecture_grassmannians_v3_frozen.pdf` (SHA-256 `5d579b0d1ad5941f7f84eff8eec50a77c39353aa698f46e9a78c825ea93517ef`) at **`2026-12-23 16:31:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `00b6503df80e97e9b173e35e31564ed9efe77ca041413dc2c011d1f986a47570`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `residual_category_conjecture_grassmannians_v3_frozen.pdf.ots` certifies `residual_category_conjecture_grassmannians_v3_frozen.pdf` (SHA-256 `5d579b0d1ad5941f7f84eff8eec50a77c39353aa698f46e9a78c825ea93517ef`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25573067
- **GitHub:** https://github.com/david44hello/paper_residual-category-conjecture-grassmannians/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25573067`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_residual-category-conjecture-grassmannians/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_residual-category-conjecture-grassmannians`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_residual-category-conjecture-grassmannians (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `residual_category_conjecture_grassmannians_v3_frozen.pdf` and `residual_category_conjecture_grassmannians_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
