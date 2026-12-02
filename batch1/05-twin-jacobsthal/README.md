# Ancillary Verification Suite for `twin_jacobsthal_bounds_v2_pass219_o105.tex`

**Title:** Explicit Polynomial and Rankin--Selberg Bounds for the Two-Residue and Twin Jacobsthal Functions
**Author:** Alben Weeks (`weeks.alben@gmail.com`)
**Date:** November 28, 2026 (`Pass 219` / `Option A` Final Release; Zenodo DOI `10.5281/zenodo.24376219`)

## Companion Lean 4.19.0 Release Archive

- `TwinJacobsthal_OptionA_18of18_FinalRelease_Trust0_Lean419.zip` : `700d2c80005d4d4bdd9c2bd94b7389f29df87076946a7e62ad2cac796d6cf162` (`12,474/12,474` `SHA256SUMS` verified; `12,468` local `.lean` modules; `74/74` `GoalStatements.lean` declarations audited under `--trust=0` with exact axiom union `#[propext, Classical.choice, Quot.sound]`)
  - Embedded `GoalStatements.final.axioms.log` : `0719f33a505de3a4d754fd3906ac61b15c5d4d188918921af8fca092611605f6`
  - Embedded `BuildVerification.2026-11-28.log` : `4481de9805c556b9a07f786aab5df492fd78a9fda7f2e235fe1aee393d48257e`

## Quick Verification Commands

```bash
# 1. Fast algebraic, witness, Rankin-Selberg, and Salazar checks (< 20s):
python3 anc/twin_jacobsthal_prototype.py
python3 anc/twin_jacobsthal_richert_rankin_audit.py --rankin-only
python3 anc/salazar_lean_certificates.py

# 2. Full deterministic 64-bit witness bridge (~21s):
g++ -O3 -std=c++17 anc/twin_jacobsthal_witness_bridge.cpp -o witness_bridge && ./witness_bridge

# 3. Full outward-rounded s = 277/64, s = 2187/512, and 9,260-box 2D Richert audits:
python3 anc/twin_jacobsthal_sieve_audit.py
python3 anc/twin_jacobsthal_richert_rankin_audit.py
```

## Synchronized SHA-256 Manifest

- `twin_jacobsthal_bounds_v2_pass219_o105.tex` : `a7a94993bcc5daea1a0f5be81342c52bb39ebcea44672a957394c71172df0615`
- `anc/richert_dp_1024_mesh.tsv` : `e637ebb0fba7fffb1d9209e0c4a50fac1ce37006998098286027f34e799aa7e6` — Pure-rational Delta s = 1/1024 Buchstab--Selberg DP mesh used by twin_jacobsthal_richert_rankin_audit.py (Thm. 4.7(2))
- `anc/salazar_j11_certificates.json` : `0b9e6393def765a0208eff6dad8e6f23b4448d5c605a906f0db5ca70e2ff6dd4` — Exact prime-pair and hitting-set UNSAT certificate bundle for J(1..11) (Thm. 5.3)
- `anc/salazar_lean_certificates.py` : `a1f40e4696ed59e4546713244bbe6cbc9d9f8ee782eb3be0d496142aca547519` — Pure-integer certificate generator and verifier for N <= 31,130 and exact J(1..11) (Thm. 5.3)
- `anc/twin_jacobsthal_exact_solver.cpp` : `270050c280fd02d330b2b4d0d91e0c5b0dd17590c92624005e3aae0c5804eecd` — Prefix-shared branch-and-bound + bit-parallel exact solver for C_2^{>=5}(1..11) and J_2^{max}(1..13) (Thm. 5.2)
- `anc/twin_jacobsthal_prototype.py` : `014d3a51f5ae20a44bf2eefbd0df83fc8fb87cead3630349e3e0e4988a8b7cc0` — Exact CRT, bootstrap, and witness verifiers (Props. 2.1, 2.3, 2.6; Tables 2 & 4)
- `anc/twin_jacobsthal_richert_rankin_audit.py` : `346997764602fdb4136ef35f40feec67066c5f259d93f61330749b48ceeb5944` — Outward-rounded Thm. 2.4(2) Rankin audit, Prop. 3.4 all-length y > 2 sharp ladder + unit-dilated 2D wheels, and Thm. 4.7 Richert audit
- `anc/twin_jacobsthal_sieve_audit.py` : `d79f2a7126715f7911fff77c5f7666aaf7038053709d0dcd35856d1e1fd2921c` — Outward-rounded 42-digit Decimal + IEEE-754 s = 277/64 and high-scale 2D sieve audit (Thm. 4.1, Table 5, Cor. 4.5)
- `anc/twin_jacobsthal_witness_bridge.cpp` : `3bec7422a5b15580076051dc4effb375fc3274a087e147b89ca13e5575bb6f7a` — Deterministic 12-base 64-bit Miller-Rabin + <= 10^6 factorization across all finite bridge intervals (Thm. 4.7(1))
- `anc/width160.json` : `421d41e8f30782fffbfda762e02805748ca8d4c671d3afeb4a4b99c938226842` — 87,912-state exact covering certificate for C_2^{>=5}(11) = 159 (replayed in Lean Pass93.Exact160)
- `anc/width320_k12.json` : `0ac93354b6f6ad171c89ea51cb233d805fa4196b0a1ec357415ea0bd1a075f6f` — Radix-65,536 CompactCoverCode87 certificate proving C_2^{>=5}(12) <= 319 (75 branch nodes; Lean sharpens to <= 318)
- `anc/width480_k13.json` : `a1ac7c763c1d245396656ef67db44e9ba80a64ce0ed4b618d9ba19286c795c8e` — Radix-65,536 certificate proving C_2^{>=5}(13) <= 479 (Lean proves <= 532; closes J_2^{max}(13) = 960)
