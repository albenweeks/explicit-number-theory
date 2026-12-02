# Euler-Cell Continuation, Reflected Zero Bounds, and Explicit Prime-Distribution Estimates for zeta(s) (v8)

- **Author**: Alben Weeks (`weeks.alben@gmail.com`)
- **Zenodo DOI**: `10.5281/zenodo.24376254`
- **Lean Toolchain**: `Lean (version 4.19.0, x86_64-w64-windows-gnu, commit 6caaee842e94, Release)`
- **Mathlib Commit**: `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- **External Kernel Checker**: `lean4checker` commit `e11f65c651edd58d68ba260015d2bfde5102cd7f` (`v4.19.0`)

## Deposit Contents

1. `riemann_zeta_euler_cells_v8.pdf` — Compiled 23-page manuscript (`0` LaTeX warnings, `0` overfull/underfull boxes).
2. `riemann_zeta_euler_cells_v8.tex` — Self-contained LaTeX source (`\zenodolivetrue` toggle on line 49).
3. `EulerCell_Lean419_SourceRepo.zip` — Complete standalone Lean 4.19.0 Lake repository containing all `1078` first-party `.lean` modules, `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, and clean from-source build + `lean4checker --fresh` logs in `evidence/`.
4. `EulerCell_V8_Python_Verifiers.zip` — All 7 exact zero-float rational (`int` / `fractions.Fraction`) Python verification scripts.
5. `SHA256SUMS.txt` — SHA-256 checksums for every file in this deposit.

## Clean Unseeded From-Source Build & `lean4checker --fresh` Receipt

- **Host**: `Windows 10 (AMD64)` (`LEAN_NUM_THREADS=2`)
- **Clean From-Source `lake build`**: `1078` first-party modules compiled from `.lean` source (`seeded_verification = false`, `Exit code: 0`; see `evidence/clean-lake-build.log`).
- **Import-Closure Isolation**: `GapImportAudit` verified `4136` compiled imports of `GoalStatementsV8` with `0` `BrunTitchmarsh*` / `V5BTLadder*` dependencies.
- **Axioms**: Strictly `[Classical.choice, Quot.sound, propext]` across both `Lean.CollectAxioms` and independent `.olean` proof-object traversal (`evidence/axiom-inventory-v6.json`, `evidence/axiom-inventory-v8.json`).
- **`lean4checker --fresh` Kernel Replay**:
  - `lake env lean4checker --fresh GoalStatementsV6` -> `Exit code: 0` (108m 38.813s)
  - `lake env lean4checker --fresh GoalStatementsV8` -> `Exit code: 0` (24m 52.594s)
  - `lake env lean4checker --fresh GapImportAudit` -> `Exit code: 0` (25m 52.078s)
  - `lake env lean4checker --fresh RiemannZetaVerified` -> `Exit code: 0` (38m 13.390s)

## Reproducing from Source

```sh
unzip EulerCell_Lean419_SourceRepo.zip
cd EulerCell_Lean419_SourceRepo
sha256sum -c SHA256SUMS.txt
python3 scripts/check_source_closure.py
lake exe cache get
lake build GoalStatementsV6 GoalStatementsV8 GapImportAudit EulerCellFrozen EulerCellOverlays
lake env lean4checker --fresh GoalStatementsV6
lake env lean4checker --fresh GoalStatementsV8
lake env lean4checker --fresh GapImportAudit
lake env python3 scripts/audit_goals.py V6 V8
```
