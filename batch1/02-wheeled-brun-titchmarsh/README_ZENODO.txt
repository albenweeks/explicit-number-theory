Explicit Wheeled Brun–Titchmarsh Inequalities and Sharp All-Interval Shift Constants
====================================================================================
Author              : Alben Weeks (ORCID: 0009-0001-6932-0833, weeks.alben@gmail.com)
Zenodo v2 DOI       : 10.5281/zenodo.24376490 (new version of 10.5281/zenodo.24285322)
License             : Creative Commons Attribution 4.0 International (CC BY 4.0)

Files in This Deposit
---------------------
1. `explicit_wheeled_brun_titchmarsh_pass53.pdf`
   16-page compiled manuscript PDF (SHA-256 `fd71d480005c61ca025fa3b21dafb63baed97d624e6c6d48ccfc5bcfdebe754b`;
   `0` warnings and `0` overfull/underfull boxes after three passes of `pdflatex`
   or `lualatex`, or via `latexmk`).
2. `explicit_wheeled_brun_titchmarsh_pass53.tex`
   Self-contained 7-bit ASCII LaTeX source (SHA-256 `34732fa48c23074e1f3e1a3d54994c3b5d9513d70a08ffbd43da5ea9cf9d3eac`).
3. `BrunTitchmarsh_Pass50_Monolithic_Lean419.zip`
   Monolithic Lean 4.19.0 / Mathlib (`c44e0c8ee63ca166450922a373c7409c5d26b00b`) Lake
   workspace (`7165374` bytes, `2,558` files, SHA-256 `2d8b14fd5aa0e4a47f2503820689c52da0cfacfe985e57a8e88f0c12bcafb859`),
   containing all `2,519` first-party `.lean` modules (`143` public exports in
   `BrunTitchmarsh.SiblingExports50`, including `twin_nearSharp_stability` for
   Theorem 1.2(2)), `audit/replay.sh`, `audit/compare_frozen_types.py`, and
   verification receipts from the clean-room 2,519-module `lake build`, the
   incremental `SiblingExports50` leaf rebuild, and the full fresh-kernel replay
   `lean4checker --fresh BrunTitchmarsh.SiblingExports50` (`v4.19.0`, commit
   `e11f65c651edd58d68ba260015d2bfde5102cd7f`, wall-clock `22043s`, `Exit code: 0`).
4. `verify_pass52_upgrades.py`
   Standalone zero-float pure-rational Python verifier (`< 0.2 s` runtime,
   SHA-256 `76aa816de67b0397e8efe9ab636dba8854895e7c89787abfcf88e9655185f663`; placed at the flat deposit root on Zenodo,
   corresponding to `anc/verify_pass52_upgrades.py` in arXiv's ancillary layout
   referenced in Section 6 of the manuscript, and identical to
   `audit/verify_pass52_upgrades.py` inside the Lean archive). Checks
   Proposition 4.5's `eta_1`-free 256-wheel inclusion-exclusion optimality over
   `W_0 | Q_8`, `j(30,030) = 22`, the complete `2 <= k <= 50` cluster / `x = 0` /
   `0.9`-stability audit, and the exact 36-integer sub-PNT classification. The
   four unchanged v1 ancillary scripts (`bt_analytic_constants.py` `91231112...`,
   `bt_cluster_audit.py` `847e1031...`, `bt_selberg_bridge.py` `2ee7a55a...`, and
   `verify_bt_all.py` `e2001bcc...`) remain permanently archived in frozen Zenodo
   v1 record `doi:10.5281/zenodo.24285322`.
5. `LICENSE.txt` and `SHA256SUMS.txt`
   CC BY 4.0 license text and SHA-256 checksums for all deposit files (`sha256sum -c SHA256SUMS.txt`).
