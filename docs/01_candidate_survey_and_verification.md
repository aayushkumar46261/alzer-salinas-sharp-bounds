# Candidate Survey and Literature Verification Record

**Date of literature check:** December 22, 2026  
**Databases checked:** OpenAlex API, Semantic Scholar API, Crossref API, arXiv API, zbMATH Open, Google/web search (`search_web`).

---

## 1. Candidate Pool (18 Documented Problems)

| # | Problem (short title) | Original source / author / institution | Year | Area | Open status | Access. (1-10) | Decision |
|---|---|---|---|---|---|---:|---|
| 1 | **Alzer–Salinas functional inequality** (Case $f(0)=0$ without diff. at $0$, and Case $f(0)\neq 0$ optimal bounds) | H. Alzer (independent, Germany) & L. C. Salinas (UTFSM, Chile), *Comput. Methods Funct. Theory* 20:623–627; follow-up W. Fechner (Lodz Univ. of Technology), *CMFT* 23:557–562 | 2020 / 2022–2023 | Real analysis / Functional inequalities | **Strong evidence of unresolved status** (0 citations for Fechner 2022; 1 citation for Alzer–Salinas 2020 across OpenAlex, Semantic Scholar, Crossref) | **10** | **SELECTED** |
| 2 | First Jones Problem: $E(2^{-n} + (-1)^n 3^{-n})$ | R. Jones (2011); Głąb & Prus-Wiśniowski `arXiv:2512.17285`, Prob. 2 | 2011 / 2025 | Real analysis / Series | **Resolved** (Cantor set of positive measure) | 8 | Rejected (solved) |
| 3 | Second Jones Problem: $\lim x_{n+1}/x_n$ with Cantorval $E(x_n)$ | R. Jones (2011); Głąb & Prus-Wiśniowski `arXiv:2512.17285`, Prob. 4 | 2011 / 2025 | Real analysis / Series | **Resolved** (Pratsiovytyi, Vynnyshyn, Vynnyshyn 2026) | 8 | Rejected (solved) |
| 4 | Głąb–Prus-Wiśniowski Prob. 3: $E(x_n)$ for $x_{2n-1}=2^{-(2n-1)}, x_{2n}=2^{-(2n+1)}$ | S. Głąb & F. Prus-Wiśniowski, `arXiv:2512.17285` | 2025 | Real analysis / Series | Apparently unresolved | 7 | Runner-up |
| 5 | Głąb–Prus-Wiśniowski Prob. 10: $C+C'$ Cantor, $C+C''$ Cantorval | S. Głąb & F. Prus-Wiśniowski, `arXiv:2512.17285` | 2025 | Real analysis / Topology | Apparently unresolved | 6 | Rejected (< 7) |
| 6 | Głąb–Prus-Wiśniowski Prob. 11: $C+D'$ Cantorval, $C+D''$ interval | S. Głąb & F. Prus-Wiśniowski, `arXiv:2512.17285` | 2025 | Real analysis / Topology | Apparently unresolved | 6 | Rejected (< 7) |
| 7 | Głąb–Prus-Wiśniowski Prob. 12: $D+D'$ Cantorval, $D+D''$ interval | S. Głąb & F. Prus-Wiśniowski, `arXiv:2512.17285` | 2025 | Real analysis / Topology | Apparently unresolved | 6 | Rejected (< 7) |
| 8 | Głąb–Prus-Wiśniowski Prob. 13: constant 3 in central Cantor sum criterion | S. Głąb & F. Prus-Wiśniowski, `arXiv:2512.17285` | 2025 | Real analysis / Topology | Apparently unresolved | 6.5 | Rejected (< 7) |
| 9 | Głąb–Prus-Wiśniowski Prob. 14: $\operatorname{int}(C-C)\neq\emptyset \implies 0 \in \operatorname{int}(C)$ | S. Głąb & F. Prus-Wiśniowski, `arXiv:2512.17285` | 2025 | Real analysis / Series | Apparently unresolved / actively targeted | 7 | Rejected (active) |
| 10 | Velleman's Open Problem on $\lambda$-permutations | D. Velleman (2006); Polymath Jr. arXiv | 2006 | Calc II / Series | Partially resolved (Type R restricted case) | 7.5 | Runner-up |
| 11 | Farhi's Symmetry Problem on Mean Functions | B. Farhi, *Colloq. Math.* | 2010 / 2013 | Real analysis / Means | **Resolved** (L. Mihoković 2023, `arXiv:2112.07489`) | 8 | Rejected (solved) |
| 12 | Nishizawa's Power-Exponential Open Problem | Y. Nishizawa | 2010s | Calc I / Inequalities | **Resolved** (Malešević, Lutovac, Banjac 2018) | 9 | Rejected (solved) |
| 13 | Chen–Mortici Open Problem on $\gamma$ | C.-P. Chen & C. Mortici | 2010s | Calc II / Sequences | **Resolved** (Shijun Yang via Bell polynomials) | 8 | Rejected (solved) |
| 14 | Qi's Eighth Open Problem ($1/\arctan x$ complete monotonicity) | F. Qi & R. P. Agarwal | 2010s | Calc I / Real analysis | **Resolved** (A. Venkata Lakshmi 2021) | 7 | Rejected (solved) |
| 15 | Smale's Mean Value Conjecture | S. Smale | 1981 | Complex analysis | Famous open problem | 5 | Rejected (famous/advanced) |
| 16 | Characterization of Derivatives | W. H. Young; Zahorski; Bruckner | 1911+ | Real analysis | Famous/broad open problem | 5 | Rejected (famous/advanced) |
| 17 | Alzer–Berg Complete Monotonicity Problem | H. Alzer & C. Berg | 2000s | Special functions | Open/partial (V. Krasniqi 2026) | 5.5 | Rejected (< 7) |
| 18 | Sahoo–Riedel Functional Equation (Cauchy MVT) | P. K. Sahoo & T. Riedel (Univ. of Louisville) | 1998 | Calc I / Functional eq. | Partially resolved (Balogh–Ibrogimov–Mityagin 2016) | 7 | Runner-up |

---

## 2. Verification Record for Selected Candidate (Alzer–Salinas Functional Inequality)

| Check | Result |
|---|---|
| Original paper located | **Yes** — H. Alzer & L. C. Salinas, *Comput. Methods Funct. Theory* 20 (2020), 623–627, DOI `10.1007/s40315-020-00327-8` |
| Exact statement identified | **Yes** — $f(x)f(y) - f(xy) \le f(x) + f(y) - f(x+y)$ for all $x, y \in \mathbb{R}$, verified via OpenAlex, Semantic Scholar, Crossref, and DNB metadata |
| Forward citations investigated | **Yes** — OpenAlex, Semantic Scholar, and Crossref all report **1 citation** to Alzer–Salinas (2020) (namely Fechner 2022/2023) and **0 citations** to Fechner (2022/2023) |
| Equivalent formulations searched | **Yes** — Searched $(f(x)-1)(f(y)-1) + f(x+y) - f(xy) \le 1$ and $g(x)g(y) + g(x+y) - g(xy) \le 1$ |
| Subsequent proofs searched | **Yes** — No proofs or counterexamples found after Fechner (2022/2023) |
| Counterexamples searched | **Yes** — None found in literature; we conduct our own systematic algebraic & Python search |
| Generalizing theorems investigated | **Yes** — Checked functional equation literature (*Aequationes Mathematicae*, *CMFT*, *Results in Mathematics*) |
| Author's later work checked | **Yes** — Checked OpenAlex 2022–2026 publications of W. Fechner, H. Alzer, and L. Salinas; no follow-up on this inequality |
| Dissertations and preprints checked | **Yes** — Searched arXiv and web indexes; no preprints or theses found resolving it |
| Remaining uncertainty documented | **Yes** — Springer PDF access is gated/bot-checked, so exact wording of Fechner's Section 3 remarks relies on public abstracts/metadata (DNB, OpenAlex, Semantic Scholar, Crossref). Literature checked through December 22, 2026. |

**Open-status classification:** **Strong evidence of unresolved status** for the relaxed-regularity / optimal-bounds questions on the Alzer–Salinas inequality.

---

## 3. Mandatory Accessibility Test (Selected Problem)

1. **Can the exact statement be understood using Calc I–III and basic reasoning?** Yes: it is a single algebraic inequality involving $f(x), f(y), f(xy), f(x+y)$ for $f : \mathbb{R} \to \mathbb{R}$.
2. **Can all important definitions be explained without graduate math?** Yes: function, continuity, differentiability at $0$, boundedness, constant function, identity function.
3. **Can you understand what a proof or counterexample must establish?** Yes: either prove every solution in a given class must be trivial ($0$, $x$, or a constant), or exhibit an explicit function satisfying the inequality for all $x, y \in \mathbb{R}$ that is not on the known list.
4. **Are prerequisites learnable from undergraduate texts?** Yes: basic proofs, inequalities, and introductory real analysis.
5. **Can the problem be approached incrementally?** Yes: start with simple substitutions ($x=0$, $y=0$, $y=1$, $y=-1$, $y=-x$), shift by $g = f - 1$, test candidate functions, prove bounds, then study regularity.

### What I Need to Know

- **Already known (Calc I–III):** Real functions $f:\mathbb{R}\to\mathbb{R}$, continuity, differentiability at a point, inequalities, basic function families (polynomials, trig, piecewise linear, step functions).
- **To learn / practice:** Direct substitution strategies for functional inequalities, proof by contradiction, supremum/infimum for boundedness, and basic Lean 4 tactic proofs (`linarith`, `nlinarith`, `ring`, `positivity`).
