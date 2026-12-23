# Cryptographic Timestamp Proof — paper_bose-gas-superfluid-transition-temperature (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bose-gas-superfluid-transition-temperature (v3)`
- **Proof Package Generated:** `2026-12-23 03:11:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f4246c0160da71f5f63ca0282a19f4c7e42a6950a772cbb021bad8ce3365d86d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:11:18 UTC** (signed by DigiCert, serial `0xA84AC20B00C187C7A613038D69DA92`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:11 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bose_gas_superfluid_transition_temperature_v3_frozen.pdf` | 594,204 | `c2d3be8b5a5fe90a21f508dea4e097e6efda5540a8eb3ec7ebe772a5e5d6c195` |
| `bose_gas_superfluid_transition_temperature_v3.tex` | 88,738 | `a308cac9cb293253df0e8bbb5ab529ac5ebd1ddc4a42ef4d5f62b1956d3a0526` |
| `bose_gas_superfluid_transition_temperature_v3_source.zip` | 28,769 | `ef03e075587f03acc71371a492af8712ee3b7c26ea94d33b0e8f09cde7e1edbb` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f4246c0160da71f5f63ca0282a19f4c7e42a6950a772cbb021bad8ce3365d86d`) at **`2026-12-23 03:11:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bose_gas_superfluid_transition_temperature_v3_frozen.pdf.tsr` certifies `bose_gas_superfluid_transition_temperature_v3_frozen.pdf` (SHA-256 `c2d3be8b5a5fe90a21f508dea4e097e6efda5540a8eb3ec7ebe772a5e5d6c195`) at **`2026-12-23 03:11:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f4246c0160da71f5f63ca0282a19f4c7e42a6950a772cbb021bad8ce3365d86d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bose_gas_superfluid_transition_temperature_v3_frozen.pdf.ots` certifies `bose_gas_superfluid_transition_temperature_v3_frozen.pdf` (SHA-256 `c2d3be8b5a5fe90a21f508dea4e097e6efda5540a8eb3ec7ebe772a5e5d6c195`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25453248
- **GitHub:** https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25453248`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bose_gas_superfluid_transition_temperature_v3_frozen.pdf` and `bose_gas_superfluid_transition_temperature_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
