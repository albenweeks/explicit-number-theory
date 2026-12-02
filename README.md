# Explicit Number Theory — Bounds, Constants, and Lean 4 Formalizations

**Author:** Alben Weeks (`weeks.alben@gmail.com`, ORCID: [0009-0001-6932-0833](https://orcid.org/0009-0001-6932-0833))

This repository tracks an ongoing, modular research program in explicit analytic and multiplicative number theory. Rather than attacking famous unsolved conjectures head-on in isolation, the focus is on sharp explicit constants, zero-float rational certificates, and reusable donor lemmas (wheeled sieves, Jacobsthal/Bonferroni staircases, Mertens/LPF telescoping, Parseval large-sieve bounds, and Euler-cell estimates) that compose cleanly to tighten downstream bounds.

## Verification Standards

- **Lean 4.19.0 (`--trust=0`)**: Completed formalizations are audited with `--trust=0`, zero `sorry`, zero `native_decide`, and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. Any external literature inputs (where applicable) are passed as explicit Lean theorem arguments rather than hidden custom axioms.
- **Zero-Float Python Verifiers**: Analytic constants are independently checked with exact rational or outward-rounded high-precision arithmetic.
- **Permanent Archival**: Published PDFs and frozen archives carry permanent Zenodo DOIs (mirrored on HexagonMath). Full multi-thousand-file Lean 4 archives are attached untouched under [GitHub Releases](https://github.com/YOUR_USERNAME/explicit-number-theory/releases) so SHA-256 checksums match Zenodo byte-for-byte.

## Batch 1 — Unconditional Foundations (Live)

All Batch 1 papers are strictly unconditional (RH/GRH-free).

| # | Paper | Folder | Zenodo DOI | Lean 4.19.0 Status |
|---|---|---|---|---|
| 1 | Non-Bridged Euler-Cell Zeta (`v8`, 23 pp.) | [`batch1/01-non-bridged-zeta`](batch1/01-non-bridged-zeta) | [10.5281/zenodo.24376254](https://doi.org/10.5281/zenodo.24376254) | Complete (`--trust=0`), full archive in Releases |
| 2 | Explicit Wheeled Brun–Titchmarsh Inequalities (`Pass 53`, 16 pp.) | [`batch1/02-wheeled-brun-titchmarsh`](batch1/02-wheeled-brun-titchmarsh) | [10.5281/zenodo.24376490](https://doi.org/10.5281/zenodo.24376490) | Complete (`2,519` `.lean` files, `lean4checker --fresh`), full archive in Releases |
| 3 | Explicit Modulo-6 Parseval Large-Sieve Bounds for Twin Primes & Brun's Constant (`V44`, 26 pp.) | [`batch1/03-twin-brun-parseval`](batch1/03-twin-brun-parseval) | [10.5281/zenodo.24376138](https://doi.org/10.5281/zenodo.24376138) | Complete, full archives in Releases / Zenodo |
| 4 | Explicit Polynomial Bounds for Jacobsthal's Function (`V2.50`, 25 pp.) | [`batch1/04-jacobsthal-bounds`](batch1/04-jacobsthal-bounds) | [10.5281/zenodo.24376184](https://doi.org/10.5281/zenodo.24376184) | Complete (`15/15` `--trust=0`, `509/509` local replay; parameterized by Dusart 2018 Thm 5.6 & `FiniteProofDAG`) |
| 5 | Explicit Polynomial and Rankin–Selberg Bounds for Two-Residue & Twin Jacobsthal (`v2_pass219_o105`, 28 pp.) | [`batch1/05-twin-jacobsthal`](batch1/05-twin-jacobsthal) | [10.5281/zenodo.24376219](https://doi.org/10.5281/zenodo.24376219) | Complete (`74/74` `GoalStatements.lean`, `--trust=0`, `12,474` verified files in Releases) |
| 6 | Sub-Cubic $P_2$ ($\beta = 9/4$) & Oppermann $P_3$ (`Pass 152 v3`, 45 pp.) | *Pending final local compile* | `10.5281/zenodo.24376075` (reserved) | `28,104` modules / `53` manuscript roots (`--trust=0`), awaiting final clean local rebuild |

## Upcoming Batches (In Progress)

Roughly 35 additional interconnected manuscripts (Batches 2–8) are in active development—covering Goldbach almost-primes, bridged Euler-cell zeta, wheeled Mertens/LPF telescoping, explicit Bombieri–Vinogradov, log-free zero-density, Buchstab–Selberg switching, smooth numbers, Pólya–Vinogradov/Burgess, Linnik, Chebotarev, `abc` exceptional sets, linear forms in logs, circle method, and quadratic sieves. Papers are added here only after passing zero-float auditing and acyclic dependency checks.

## Disclosure of AI Assistance

Portions of manuscript editing, zero-float verifier scaffolding, and Lean 4 formalization were developed with assistance from AI tools (OpenAI ChatGPT/Codex, Google Gemini, and Anthropic Claude). All mathematical definitions, theorem statements, verifiers, and local Lean `--trust=0` builds are audited and verified by the author, who takes sole responsibility for the work.