# Zenodo Deposit Manifest — Explicit Modulo-6 Parseval Large-Sieve Bounds for Twin Primes and Brun's Constant (V44)

- **Author:** Alben Weeks (`weeks.alben@gmail.com`)
- **Zenodo Record DOI:** `https://doi.org/10.5281/zenodo.24376138`
- **Date:** November 29, 2026
- **Toolchain:** `Lean 4.19.0`, `Mathlib` commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3 standard library

## 1. Complete 12-File Zenodo Deposit Structure (`10.5281/zenodo.24376138`)

### A. Five Top-Level Manuscript, Verifier, and Manifest Files
1. `explicit_mod6_twin_brun_sieve_v44.pdf` — Final 26-page compiled manuscript (`760,615` bytes, SHA-256 `7a94a22387a3feab950aac861631caff315b067263740c56eb26e6d2e2318324`).
2. `explicit_mod6_twin_brun_sieve_v44.tex` — Self-contained 7-bit ASCII LaTeX source (`109,957` bytes, SHA-256 `98f9daf33f40abdd7fa3665b34fc4d9e25804d78c38962a7147a6701bc0de77b`).
3. `verify_twin_brun_parseval_v44.py` — Standalone zero-float Python 3 rational verifier checking Audits 1--11 (`115,349` bytes with trailing newline, SHA-256 `0ce47da2cf4616ec81f7a68b7e8b64d5f945f0eb0cc9d7ecf6c66c34e4c960e3`; `115,348` bytes without trailing newline, SHA-256 `3c014cf380806a8bdd495e05ad15146a75fe057b85b1a84b5767edc14f9f0bdc`).
4. `ZENODO_README.md` — This manifest.
5. `SHA256SUMS.txt` — Master SHA-256 manifest covering all 12 deposit files below.

### B. Seven Sub-100 MB Compiled Lean 4.19.0 Overlay Archives (Uploaded as Sibling Files in the Same Zenodo Record)
6. `TwinBrunSieve_Pass119_Final_V44_Lean419.zip` (`42,192,494` bytes, SHA-256 `d134072bdae79a317c178409be1f42deffd329d60ac7cec00a7a151da7e37f0a`, preserved 100% byte-untouched; `99/99` internal `MANIFEST.sha256` entries verified; `517` audited roots across `8,044` transitive modules and `251,398` reachable constants). Note: `references/` inside `Pass119` carries the earlier pre-framing manuscript snapshot (`1cf22db1...` / `61e7031b...`); zero mathematical formulas, numerical bounds, Python checks, or Lean declarations changed in the final top-level manuscript.
7. `TwinBrunSieve_Pass118_AllScale_V44_Lean419.zip` (`75,683,185` bytes)
8. `TwinBrunSieve_Pass111_Quarter_Abel_Verified_Part1of1_Sources.zip` (`464,266` bytes)
9. `TwinBrunSieve_Pass110_V40_Donor_Integration_Part1of1_Sources.zip` (`64,709,627` bytes — includes the 77 bundled `Goldbach.*` quarter-power modules imported by `DonorQuarter110` and the 351 rank-row modules)
10. `TwinBrunSieve_Pass88_Continuation_Part1of1_Sources.zip` (`8,391,447` bytes)
11. `TwinBrunSieve_Pass82_Overlay_Part1of2_Sources.zip` (`7,872,189` bytes)
12. `TwinBrunSieve_Pass82_Overlay_Part2of2_Cache.zip` (`86,884,328` bytes)

## 2. Quick Verification

```bash
# Verify standalone zero-float Python 3 rational audits (Audits 1-11)
python3 verify_twin_brun_parseval_v44.py

# Verify all 12 deposit files against SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
```
