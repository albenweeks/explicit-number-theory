# Explicit Polynomial Bounds for Jacobsthal's Function (Edition V2.50)

Author: Alben Weeks (weeks.alben@gmail.com)
Archive DOI: 10.5281/zenodo.24376184
Date: November 29, 2026

## Contents

- `jacobsthal_explicit_polynomial_bound_v2_50.pdf`: Publication-ready manuscript (25 pp., 0 warnings, 0 overfull boxes across 3x pdflatex and 3x lualatex).
- `jacobsthal_explicit_polynomial_bound_v2_50.tex`: Complete LaTeX source.
- `verify_all.py`: Master Python 3 verification runner (`check_certificate.py` + full outward-rounded `audit_analytic_constants.py`).
- `check_certificate.py` and `certificates/upper_bounds_1_to_434.json`: Zero-float Python 3 verifier and 89,515-node proof-DAG certificate (868 roots) for `1 <= x <= 434`, checking all sharp Lemma 4.1 integer envelopes (including `U_H(x)^2 <= 4 x^5`, `0.62`, `0.244`, and `0.186`).
- `audit_analytic_constants.py`: Full 2,542-line zero-float outward-rounded 80-digit `Decimal` audit (`getcontext().traps[Inexact] = True`) verifying the 9-rung Mertens ladder, theta = 1, 3/2, and 7/4 Rosser-Iwaniec support contractions and moment brackets, all split-window schedules at `p_x = 45,999,999` (`z = 4.6e7`) with certified per-rung caps below `4.6e7` and conservative BJS25 Table 1 envelope `C_2 <= 150` above `4.6e7`, all pure-power bounds (`2.57`, `12.96`, `20.82`), Corollary 1.5 (`psi = 78/357/700` and `ZF` factor `B = 171`, including unconditional RH `ZF(1/2)` constant `76,853`), and Corollary 1.6 (shifted prime bands, Oppermann `23/40`, and Mills constants). Runtime: ~250-310 s on a single core.
- `FiniteProofDAGPythonReplay.json`: Reference DAG replay summary.
- `MasterManuscriptCompleteV248Axioms.log`: Verbatim local Lean 4.19.0 (`mathlib4` `c44e0c8ee63ca166450922a373c7409c5d26b00b`, `--trust=0`) axiom audit across all 15/15 exported declarations in `AuditMasterManuscriptCompleteV248.lean`, using strictly `[propext, Classical.choice, Quot.sound]` after an incremental local replay of all 509/509 release-graph modules over the frozen baseline `.olean` cache.
- `Build-MasterParallelV248.ps1`: Parallel Windows PowerShell 5.1+ replay script for the companion Lean 4.19.0 source archive (`Jacobsthal_Lean419_V248_SourceRepo.zip`, archived in the same Zenodo record `10.5281/zenodo.24376184`, SHA-256: `1427f7868b0226d5f54f9d1d8ca78ec2e3d8c6f52682540d4b93186f4a95be94`).
- `ZENODO_METADATA.txt` and `SHA256SUMS.txt`: Record metadata and SHA-256 checksums.

## Lean 4.19.0 Formalization Scope (Explicit Hypotheses)

`MasterManuscriptCompleteV248.lean` formalizes five core sieve and support-contraction inputs (theta = 3/2 and theta = 7/4 support contractions, u <= 10 sieve bounds, the fixed-epsilon Lock B row `(epsilon = 7/25,000, C_2 = 150)` for all D and z, and the finite-range table; the multi-rung smaller-epsilon schedules and final numerical constants above `x >= 435` are established by the paper's proofs using BJS25 Table 1 and verified by `audit_analytic_constants.py`) with zero `sorry`, zero `native_decide`, and zero custom Lean `axiom` declarations, explicitly parameterized by two external hypotheses:
1. `CanonicalHarmonicCubeBridge`: `|sum_{p <= t} 1/p - log log t - M| <= (3/4) / (log t)^3` for `t >= 4.6e7` (implied by Dusart, Ramanujan J. 45 (2018), Theorem 5.6, which gives `<= 0.2 / (log t)^3` for all `t >= 2,278,383`).
2. `FiniteProofDAG`: the 868 root bounds for `1 <= x <= 434` (independently verified in `< 1 s` by `python3 check_certificate.py certificates/upper_bounds_1_to_434.json`).

## Quick Verification

    sha256sum -c SHA256SUMS.txt
    python3 verify_all.py
