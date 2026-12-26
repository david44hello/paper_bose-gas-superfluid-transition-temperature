# Cryptographic Timestamp Proof — paper_bose-gas-superfluid-transition-temperature (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bose-gas-superfluid-transition-temperature (v4)`
- **Proof Package Generated:** `2026-12-26 01:25:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b617c7583d9fcb7fb81fe60f3ed0fc30704fb4809066efe8d91b3c11d84f9d0a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 01:25:23 UTC** (signed by DigiCert, serial `0xD93F57E4A9E72E51699BD9CCFEFA0307`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981628 at 2026-12-26 01:58:56 UTC** (block hash `000000000000000000007561d86aff4e8d8aefce64d8208edda4afb58c7c2be3`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bose_gas_superfluid_transition_temperature_v4.pdf` | 570,311 | `e255c1f57121aa5365e0ae442702e3383e1a0e2a66fb93e2bb0d6b9d0a95bf5b` |
| `bose_gas_superfluid_transition_temperature_v4.tex` | 88,079 | `1fa9fb560696cc28c46d3bd9e491483fe526118313316275d912c73533f02400` |
| `bose_gas_superfluid_transition_temperature_v4_source.zip` | 28,490 | `30ac7d81c9fffb31b1bb192bc49aa375b28e18f55e3d1f653d985d445599b469` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b617c7583d9fcb7fb81fe60f3ed0fc30704fb4809066efe8d91b3c11d84f9d0a`) at **`2026-12-26 01:25:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bose_gas_superfluid_transition_temperature_v4.pdf.tsr` certifies `bose_gas_superfluid_transition_temperature_v4.pdf` (SHA-256 `e255c1f57121aa5365e0ae442702e3383e1a0e2a66fb93e2bb0d6b9d0a95bf5b`) at **`2026-12-26 01:25:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b617c7583d9fcb7fb81fe60f3ed0fc30704fb4809066efe8d91b3c11d84f9d0a`) — **Confirmed in Bitcoin block #981628 at `2026-12-26 01:58:56 UTC`** (block `000000000000000000007561d86aff4e8d8aefce64d8208edda4afb58c7c2be3`).
- **OpenTimestamps (`.ots`):** `bose_gas_superfluid_transition_temperature_v4.pdf.ots` certifies `bose_gas_superfluid_transition_temperature_v4.pdf` (SHA-256 `e255c1f57121aa5365e0ae442702e3383e1a0e2a66fb93e2bb0d6b9d0a95bf5b`) — **Confirmed in Bitcoin block #981628 at `2026-12-26 01:58:56 UTC`** (block `000000000000000000007561d86aff4e8d8aefce64d8208edda4afb58c7c2be3`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25643796
- **GitHub:** https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25643796`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bose_gas_superfluid_transition_temperature_v4.pdf` and `bose_gas_superfluid_transition_temperature_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
