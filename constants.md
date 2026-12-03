# Master Index of Explicit Bounds and Certified Constants

**Repository:** [albenweeks/explicit-number-theory](https://github.com/albenweeks/explicit-number-theory)

**Author:** Alben Weeks (`weeks.alben@gmail.com`, ORCID: [0009-0001-6932-0833](https://orcid.org/0009-0001-6932-0833))

This index catalogs the explicit inequalities, numerical constants, validity domains, prior literature baselines, and verification scopes across the live **Batch 1** unconditional papers (Lean `4.19.0` with `--trust=0`, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, paired with standalone zero-float or outward-rounded Python verifiers). Every entry in Batch 1 is 100% unconditional (RH-free and GRH-free).

## 1. Primes in All Intervals and Wheeled Brun–Titchmarsh Bounds

Source: **Batch 1, Paper 2** — *Explicit Wheeled Brun–Titchmarsh Inequalities and Sharp All-Interval Shift Constants* (`Pass 53`), Zenodo DOI [10.5281/zenodo.24376490](https://doi.org/10.5281/zenodo.24376490), Repo [batch1/02-wheeled-brun-titchmarsh](https://www.google.com/search?q=batch1/02-wheeled-brun-titchmarsh).

| Quantity / Regime | Certified Explicit Inequality | Valid Domain | Prior Explicit Baseline | Verification Status | 
| ----- | ----- | ----- | ----- | ----- | 
| All-interval sharp shift $\xi_1^*$ | $\pi(x+y) - \pi(x) < \dfrac{2y}{\log y + 5/2 - \log 5}$ ($\xi_1^* = 0.8905620875\dots$, sharp at $\{2,3,5,7\}$) | All $x \ge 0,\; y > 1$ | $\le \dfrac{2y}{\log y}$ (Montgomery–Vaughan 1973); $< \dfrac{2y}{\log y + 0.8601}$ (Yamada 2023) | Lean `4.19.0` (`lean4checker --fresh`, `BrunTitchmarsh.SiblingExports50`) + zero-float Python | 
| Medium- and long-interval shift ($W_0 = 210, 30030$) | $\pi(x+y) - \pi(x) < \dfrac{2y}{\log y + 2.4225} < \dfrac{2y}{\log y + 2.42}$ | All $x \ge 0,\; y > 50$ | Ineffective $+2.81$ (Selberg) / $+3.53$ (Ramaré–Schlage-Puchta 2008); explicit $+0.8601$ (Yamada 2023) | Lean `4.19.0` (`lean4checker --fresh`) + zero-float Python | 
| Optimal $Q_8$-divisor wheel ($W_0 = 30{,}030$) | $\pi(x+y) - \pi(x) < \dfrac{2y}{\log y + 2.435468}$ ($+2.4354683$ for $y \ge 10^{16}$; $+2.4399$ on $[10^{16}, 10^{48}]$) | All $x \in \mathbb{R},\; y \ge 1.5 \times 10^{14}$ | Asymptotic limit $+0.9912$ in Yamada (2023) all-interval framework | Lean `4.19.0` (`lean4checker --fresh`) + zero-float Python (256-wheel optimality) | 
| Shifted-origin intervals ($x \ge 2, 3, 5, 13$) | Shifts $\dfrac{8}{3} - 2\log 2$ ($x \ge 2, y > 1$); $\xi_{\mathrm{twin}}^* = 2 - \log 2$ ($x \ge 3, y > 1$); $+2.315$ ($x \ge 5, y > 12$); $\dfrac{16}{3} - 4\log 2 > 2.560744$ ($x \ge 13, 13 < y \le 2260$) | Stated $(x, y)$ ranges | $\le \dfrac{2y}{\log y}$ (Montgomery–Vaughan 1973) | Lean `4.19.0` (`lean4checker --fresh`) + zero-float Python | 
| Wheeled $\Lambda^2$ sieve sums ($W_0 = 210$) | $\lvert \Upsilon_{210}(W) - \tfrac{756}{325\pi^2} W \rvert \le 1.1949\sqrt{W}$ and $\lvert J_{210}(W) - \tfrac{8}{35}(\log W + \eta_{210}) \rvert \le \dfrac{3.5294}{\sqrt{W}}$ | All $W \ge 1$ | Progression-split $-\log W_0$ loss in unwheeled Selberg $\Lambda^2$ | Lean `4.19.0` (`2,519` modules, `143` exports) | 

## 2. Twin-Prime Counts $\pi_2(x)$ and Brun's Constant $B_2$

Source: **Batch 1, Paper 3** — *Explicit Modulo-6 Parseval Large-Sieve Bounds for Twin Primes and Brun's Constant* (`V44`), Zenodo DOI [10.5281/zenodo.24376138](https://doi.org/10.5281/zenodo.24376138), Repo [batch1/03-twin-brun-parseval](https://www.google.com/search?q=batch1/03-twin-brun-parseval).

| Quantity / Regime | Certified Explicit Inequality | Valid Domain | Prior Explicit Baseline | Verification Status | 
| ----- | ----- | ----- | ----- | ----- | 
| Modulo-6 Parseval twin-prime count $\pi_2(x)$ | $\pi_2(x) < \dfrac{8 C_2 x}{(\log x)(\log x + F_{\max}^*(x))}$ with $F_{\max}^*(y) > 7.47$ ($y \ge 5 \times 10^{11}$) and leading shift $9.753984$ | $x \ge 4 \times 10^{18}$ (GRH-free, zero $L$-function inputs) | Riesel–Vaughan (1983); Platt–Trudgian (2020); Ramaré (2026) | Lean `4.19.0` (`Pass119`, `517` audited roots) + zero-float Python (`Audits 1–11`) | 
| All-origin Fourier-regularity twin shifts | Denominator shifts rising from $+10.60$ ($\log y \ge 270$) to $+12.80$ ($\log y \ge 32{,}768$) | Stated $\log y$ ranges, all origins | Ramaré (2026) asymptotic shift $11.57$ | Lean `4.19.0` + zero-float Python (`verify_twin_brun_parseval_v44.py`) | 
| Unconditional Brun's constant $B_2$ (with published $4 \times 10^{18}$ prefix) | $1.840503 < B_2 < 2.27945721$ (and $B_2 < 2.279468$ without companion inputs) | Unconditional; takes published $\pi_2(4 \times 10^{18})$ and $B_2(4 \times 10^{18})$ as explicit hypotheses | $B_2 < 2.288513$ and conditional $\rho=1$ floor $2.28545$ (Platt–Trudgian 2020); GRH-conditional $2.1594$ (Dunn) | Upper bound in Lean `4.19.0` (`brun_ceiling_sixteen_nine_rungs_of_prefix`) + zero-float Python; lower bound in Python | 
| Table-free unconditional $B_2$ enclosure | $1.751324 \le B_2 < 2.865674$ | Unconditional, zero external prefix tables (enumeration to $4 \times 10^7$) | First self-contained table-free Lean $B_2$ enclosure | Lean `4.19.0` (`brun_forty_million_enclosure`, zero hypotheses) + zero-float Python | 

## 3. Jacobsthal's Function $h(k)$ and Single-Residue Covering Bounds

Source: **Batch 1, Paper 4** — *Explicit Polynomial Bounds for Jacobsthal's Function* (`V2.50`), Zenodo DOI [10.5281/zenodo.24376184](https://doi.org/10.5281/zenodo.24376184), Repo [batch1/04-jacobsthal-bounds](https://www.google.com/search?q=batch1/04-jacobsthal-bounds).

| Quantity / Regime | Certified Explicit Inequality | Valid Domain | Prior Explicit Baseline | Verification Status | 
| ----- | ----- | ----- | ----- | ----- | 
| Polynomial bound at exponent $\theta = 3/2$ (log-damped & log-free) | Log-damped coefficients $2.17 / 4.92 / 8.40$; log-free $0.759 / 1.03 / 1.29$; index-form $2.63 / 5.70 / 9.24$ | Split at $p_x = 45{,}999{,}999$ ($z = 4.6 \times 10^7$) | $h(k) \le 2^k$ (Kanold); $h(k) \le 2 k^{2 + 2e\log k}$ (Stevens); ineffective $O(k^2 \log^2 k)$ (Iwaniec 1978) | Lean `4.19.0` (`MasterManuscriptCompleteV248.lean`, parameterized by Dusart 2018 Thm 5.6 & `FiniteProofDAG`) + 80-digit outward Python | 
| Polynomial bound at exponent $\theta = 7/4$ | Log-damped $15.26 / 48.66 / 68.15$; index-form $17.50 / 55.00 / 73.31$ | All $k$ across schedule split $z = 4.6 \times 10^7$ | Stevens super-polynomial explicit bound; ineffective Iwaniec bound | Lean `4.19.0` (`15/15` `--trust=0`) + outward-rounded Python (`verify_all.py`) | 
| Higher-exponent & pure-power $h(\omega)$ bounds | Exponents $11/5$ ($0.62, 0.244, 0.74$) and $5/2$ ($0.186, 0.0637, 0.37$); pure-power $h(k) \le 2 k^3,\; 2.57 k^{5/2},\; 12.96 k^{9/4},\; 20.82 k^{11/5}$ | All $k \ge 1$ | Kanold $2^k$ and Stevens $2 k^{2 + 2e\log k}$ | Lean `4.19.0` + outward-rounded Python + `check_certificate.py` (`89,515`-node DAG) | 
| Near-quadratic $p_x^{2 + \psi(p_x)}$ & Oppermann / shifted bands | $1.29\, p_x^{2 + \psi(p_x)}$ with $\psi(t) = \min\{78/\ell(t)^2, 357/\ell(t)^3, 700 e^{-\sqrt{\ell(t)}/2}\}$; shifted prime bands $10.88 / 37.18 / 72.45 / 295.20$; Oppermann exponent $23/40$ | Stated prime thresholds | No prior fully explicit $2 + o(1)$ schedule with finite DAG closure | Lean `4.19.0` + outward-rounded Python (`audit_analytic_constants.py`) | 

## 4. Paired & Twin Jacobsthal Functions, Twin Almost-Primes, and Salazar's $J(k)$

Source: **Batch 1, Paper 5** — *Explicit Polynomial and Rankin–Selberg Bounds for the Two-Residue and Twin Jacobsthal Functions* (`v2_pass219_o105`), Zenodo DOI [10.5281/zenodo.24376219](https://doi.org/10.5281/zenodo.24376219), Repo [batch1/05-twin-jacobsthal](https://www.google.com/search?q=batch1/05-twin-jacobsthal).

| Quantity / Regime | Certified Explicit Inequality | Valid Domain | Prior Explicit Baseline | Verification Status | 
| ----- | ----- | ----- | ----- | ----- | 
| Twin & Ziller–Morack lower bounds | $h_2^{\mathrm{twin}}(n) \ge 1.1910\, n (\ln n)^2$ and $h_2^{\mathrm{ZM}}(n) \ge 2.3820\, n (\ln n)^2$; Rankin–Selberg $h_2^{\mathrm{twin}}(n) \ge 6.11 \times 10^{-5}\, \dfrac{n (\ln n)^4 (\ln_3 n)^2}{(\ln_2 n)^4}$ | All $n \ge 2$ (quadratic-log); $n \ge 10^{25}$ (Rankin–Selberg) | Qualitative $r (\ln r)^2 \ll C_2^{\ge 5}(r)$ (Salazar 2026, arXiv:2611.10059) | Full strength in Lean `4.19.0` (`TwinJacobsthal/GoalStatements.lean`, `74/74` `--trust=0`) + Python | 
| Paired Jacobsthal upper bounds $J_2^{\max}(n)$ | Global $s = 6$ ($z \ge 19$) + rays to $s = 5, 9/2, 137/32, 2187/512$; Python-certified $J_2^{\max}(n) \le 1{,}002.80\, p_n^{277/64}$ (and $6.88\, p_n^5$) | All $n \ge 1$ | Ineffective $O_\varepsilon(r^{4+\varepsilon})$ (Salazar 2026) | Lean `4.19.0` (`s = 6` global + rays to $2187/512$); outward-rounded Python for global $277/64 \dots 5$ constants | 
| Twin almost-prime pairs in power & Oppermann intervals | Squarefree odd twin pairs $(a, a+2)$ of type $\{P_3, P_4\}$ in $(n^4, (n+1)^4)$, $\{P_4, P_5\}$ in $(n^3, (n+1)^3)$, and $\{P_6, P_7\}$ in $(n^2, (n+1)^2)$ ($n \ge 2$) and Oppermann half-intervals ($n = 4, n \ge 7$) | All stated $n$ (unconditional) | Asymptotic large-$n$ Chen/Richert twin almost-prime bounds | Lean `4.19.0` (`74/74` declarations across `12,468` modules) + Python | 
| Salazar's restricted-Goldbach function $J(k)$ & exact $J_2^{\max}$ | $J(k) \le 898.17\, (k \ln k)^5$ ($k \ge 2$, BV-free); exact $J(1 \dots 11) = 0, 46, 58, 94, 118, 166, 184, 232, 262, 326, 362$; exact $J_2^{\max}(8 \dots 13) = 270, 378, 462, 630, 780, 960$ | All $k \ge 2$; exact values at $k \le 11$ and $8 \le n \le 13$ | Ineffective $J(r) \ll_\varepsilon r^{4+\varepsilon}$ (Salazar 2026); disproves primorial extremality for $j_2$ from $n = 8$ | Exact values & $O((k\ln k)^6)$ / ray bounds in Lean `4.19.0`; all-$k$ $898.17(k\ln k)^5$ in Python | 

## 5. Riemann $\zeta(s)$, Chebyshev Functions, Prime Counting $\pi(x)$, and Mertens Constants

Source: **Batch 1, Paper 1** — *Euler-Cell Continuation, Reflected Zero Bounds, and Explicit Prime-Distribution Estimates for* $\zeta(s)$ (`v8`), Zenodo DOI [10.5281/zenodo.24376254](https://doi.org/10.5281/zenodo.24376254), Repo [batch1/01-non-bridged-zeta](https://www.google.com/search?q=batch1/01-non-bridged-zeta).

| Quantity / Regime | Certified Explicit Inequality | Valid Domain | Role / Prior Context | Verification Status | 
| ----- | ----- | ----- | ----- | ----- | 
| Chebyshev gap $\psi(x) - \theta(x)$ | $0 \le \psi(x) - \theta(x) < 2\sqrt{x}$ (uniquely maximized on $(0, 4096^2]$ at $x = 361$) | All $x > 0$ | Sharper than Mathlib's $2\sqrt{x}\log x$; companion-free elementary proof | Lean `4.19.0` (`1,078`-module clean from-source build + `lean4checker --fresh`) + zero-float Python | 
| Mertens prime-reciprocal constant $B$ & constant $D = E_w$ | $0.261497205362 \le B \le 0.261497214631$ and $-1.3325825025 < D = E_w < -1.3325822203$ | Unconditional exact rational enclosures | High-precision kernel-checked Mertens enclosures via wheeled sieve tails | Lean `4.19.0` (`GoalStatementsV8`, `lean4checker --fresh`) + 7-script zero-float Python | 
| Stieltjes constant $\gamma_1$ & Euler-cell strip zero caps | $-0.072842 < \gamma_1 < -0.072790$ ($\lvert G''(1) - G_N''(1) \rvert \le \tfrac{5}{6} N^{-3/2}$); unit-height strip zeros in $[0,1] \times [\gamma_k - 1, \gamma_k + 1]$ capped at $\le 10, 11, 12$ | Contour- and $\Gamma$-free Euler-cell continuation across $\mathrm{Re}(s) > -3$ | Standalone `1,078`-module formal chain using $\lvert \zeta(2+it) \rvert \ge \pi^2/15$ | Lean `4.19.0` (`lean4checker --fresh`) + zero-float Python | 
| Elementary Euler-cell zero-free strip, $\pi(x)$, and Mertens tail | $\mathrm{Re}(s) \ge 1 - \dfrac{1}{67000 \log\lvert t \rvert}$ ($\lvert t \rvert \ge e^2$); $\lvert \pi(x) - \mathrm{Li_2}(x) \rvert \le \dfrac{67 C_{\mathrm{sharp}} x}{(\log x)^4}$ ($x \ge e^4$); $\left\lvert \sum_{p \le x} \tfrac{1}{p} - \log\log x - B \right\rvert \le \dfrac{9 C_{\mathrm{sharp}}}{(\log x)^3}$ ($x \ge 2e$, $C_{\mathrm{sharp}} \le 1.18 \times 10^{55}$) | Stated unconditional ranges (zero external zero-location libraries) | Compact residue-theorem-free Perron/Euler-cell formal chain | Lean `4.19.0` (`lean4checker --fresh`) + zero-float Python | 
