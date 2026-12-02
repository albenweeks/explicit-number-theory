# Pass 50 verification status

The clean-room Lake build completed from an empty first-party build
directory using Lean 4.19.0 and Mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, followed by an incremental leaf rebuild of
`BrunTitchmarsh.SiblingExports50` after adding the `twin_nearSharp_stability`
export alias (`audit/lake-build.log` records the initial clean build followed by
Lake's ~4,680 cached build-trace replay lines and `[5450/5450] Built BrunTitchmarsh.SiblingExports50`).
All 2,519 first-party modules were built from source, and the subsequent full
fresh kernel replay `lean4checker --fresh BrunTitchmarsh.SiblingExports50`
(`lean4checker` `v4.19.0`, Git checkout `C:/bt/bt50/l4c` verified via
`git -C C:/bt/bt50/l4c rev-parse HEAD` -> `e11f65c651edd58d68ba260015d2bfde5102cd7f`,
executable SHA-256 `99276ab783019deb1cb2ce0e740123adc98684043095ea58f923bd9320420ad6`,
wall-clock `22043s` from `06:06:30Z` to `12:13:54Z`) exited with code 0.

The recursive audit checked 143 Pass 50 (including `twin_nearSharp_stability`),
52 Pass 47, and 139 Pass 49 exports across 6,711 compiled imports. It found
only `propext`, `Classical.choice`, and `Quot.sound`. All 191 rebuilt frozen
export ASTs (`37,519` lines) matched `audit/frozen-types-baseline.txt`
identically up to 16 Lean `_hyg` dummy-binder hygiene tags via the shipped
`audit/compare_frozen_types.py` script invoked directly by `audit/replay.sh`.
The source closure check and the Pass 52/53 zero-float verifier
(`audit/verify_pass52_upgrades.py`, SHA-256 `76aa816de67b0397e8efe9ab636dba8854895e7c89787abfcf88e9655185f663`) also exited
with code 0.

The SHA-256 of `audit/explicit_wheeled_brun_titchmarsh_pass53.pdf` is
`fd71d480005c61ca025fa3b21dafb63baed97d624e6c6d48ccfc5bcfdebe754b`.

The complete receipts are in `audit/lake-build.log`,
`audit/lean4checker-fresh.log`, `audit/recursive-audit.log`,
`audit/frozen-signatures.log`, `audit/source-closure.log`,
and `audit/python-upgrades.log`.
