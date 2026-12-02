# Pass119 proof coverage

The overlay extends the specified Pass118 archive (SHA-256
`211cd24f001913fc161d3c43e3365671977c507f6eb311aed3a5bc588426675e`).
The release uses Lean 4.19.0 and mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.

| Manuscript result | Lean evidence | Remaining input |
| --- | --- | --- |
| Theorem 1.4(1), combined tail | `MasterCoordinator.brun_tail_sixteen_nine_rungs` bounds the tail in terms of the true prefix and count at the cutoff. It uses the 24-block replacement through `16 × 10^18` and all nine rungs above `exp(270)`. | The tail inequality itself has no finite table premise. |
| `B₂ < 2.27945721` | `MasterCoordinator.brun_ceiling_sixteen_nine_rungs` and `brun_ceiling_sixteen_nine_rungs_of_prefix` | Published prefix at `10^16`, increment through `4 × 10^18`, and endpoint count. The latter interface accepts the rounded prefix upper bound and a count lower bound. |
| `B₂ < 2.27983515` | `MasterCoordinator.brun_from_finite_enclosure_nine_rungs` | Only `brunPrefix x0 ≤ 1.840518`. |
| Remark 5.1, `B₂ < 2.279653` and `B₂ < 2.279468` | The independent Lean module verifies the 543-cell quadrature for the printed pure-MV model, bounds its far tail, and proves both arithmetic implications from explicit analytic transfer hypotheses. The attached Python file replays its numerical derivation in Audit 11. | The Lean pure-MV count estimate and all nine actual Fourier estimates from the classical MV input are open. The published finite tables also remain premises. |
| Remark 2.3 | `farey_profile_unique_max` proves the weighted statement in the attached manuscript, and `farey_max_profile_admissible` checks the maximal profile. | `farey_reflection_counterexample` refutes the reflection premise as a route to the requested conclusion. The premise even permits strict slack at `u = 1`, where the normalization forces equality with the proposed upper bound. |

In the pinned dependency view, `Brun110` and the traditional Pass77 ceiling
import companion modules transitively. In particular `Pass77Abel` imports
`TwinBrunSieve.TwinPrimeIntervals`, which imports
`BrunTitchmarsh.PrimePinning` to define the canonical finite counts.
The pure-MV module imports the independent Pass77 quadrature verifier.
`audit/pure-imports.json` records the compiled paths and checks the exclusion
rule for every transitive import of the new pure-MV module.

The synchronized `references/` folder carries the final V44 PDF
(`updated_manuscript_v44.pdf`, SHA-256 `1cf22db12be077cfcf41c770e21014a5faa23e4f004baa93feaaa03310c576f5`),
the final LaTeX source (`explicit_mod6_twin_brun_sieve_v44.tex`, SHA-256 `61e7031b4b4b0b991ce0b9516593e46ba5bb317d7d27863c55a6191d15bf8a98`),
and `verify_twin_brun_parseval_v44.py` (SHA-256
`3c014cf380806a8bdd495e05ad15146a75fe057b85b1a84b5767edc14f9f0bdc` without trailing
newline; `0ce47da2cf4616ec81f7a68b7e8b64d5f945f0eb0cc9d7ecf6c66c34e4c960e3` with
trailing newline), which runs Audits 1-11 including Audit 11.

`audit/table5-roots.tsv` maps each added Table 5 root to its defining module.
`support-sources/` carries the original source bytes for those modules, the
Certificate78–82 statement files and the nearby count sources. `Final92.lean`
owns the 440 threshold and `BrunFourier91.lean` owns the 270 threshold in the
pinned archive. The parent caches supply computational leaf modules.
`proof/` contains just the three new canonical source/object pairs.
`audit/roots.txt` includes the original 428 Pass118 roots.
The checked graph and toolchain receipts are recorded in `verification.json`.
