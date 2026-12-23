# Alzer–Salinas Functional Inequality Research Repository

Investigation, elementary proofs, numerical exploration, and Lean 4 + Mathlib formal verification for the **Alzer–Salinas functional inequality**:

$$f(x)f(y) - f(xy) \le f(x) + f(y) - f(x+y) \qquad (x, y \in \mathbb{R}).$$

## Original Sources

- H. Alzer and L. C. Salinas, *On the Functional Inequality $f(x)f(y)-f(xy)\le f(x)+f(y)-f(x+y)$*, Comput. Methods Funct. Theory **20** (2020), 623–627. DOI: `10.1007/s40315-020-00327-8`. (1 citation across OpenAlex, Semantic Scholar, Crossref as of Dec 22, 2026.)
- W. Fechner, *On a Functional Inequality of Alzer and Salinas*, Comput. Methods Funct. Theory **23** (2023), 557–562. DOI: `10.1007/s40315-022-00473-1`. (0 citations across OpenAlex, Semantic Scholar, Crossref as of Dec 22, 2026.)

## Main Result & Attribution

For solutions $f : \mathbb{R} \to \mathbb{R}$ with $f(0) > 0$:
- **Already established by Fechner (2022/2023)** (independently reproved & Lean-verified here): upper bound $2$ on $\mathbb{R}$, lower bound $-1$ on $(0, \infty)$ (and $-6$ on $\mathbb{R}$ under mild regularity), and the universal strip $[2 - \sqrt{2}, \sqrt{2}]$.
- **New improvement (Lean 4–verified):**
  - **Eventual-tail sharp global range `[-1, 2]`:** If $f(0) > 0$ and $f$ is bounded below **only on $[a, \infty)$ for some arbitrary $a \in \mathbb{R}$** (equivalently $\liminf_{x\to+\infty} f(x) > -\infty$, with *zero* assumptions on $(-\infty, a)$), we improve Fechner's global lower bound from **$-6$ to $-1$ on all of $\mathbb{R}$**.
  - **Exact sharpness:** The step family $f_a(x) = a$ ($x < 0$), $2$ ($x \ge 0$) satisfies (AS) iff $-1 \le a \le 2$, so $f_{-1}$ simultaneously attains both $-1$ and $2$.
  - **Rigid attainment & rational exclusion on $\mathbb{Q}_{>0}$:** Any $x_0$ with $f(x_0) = -1$ forces $f(m x_0) = -1$ and $f(m x_0^2) = 2$ for every integer $m \ge 1$; consequently **$f(p/q) > -1$ for all positive rationals $p/q \in \mathbb{Q}_{>0}$**.
  - **Unconditional bounds (no regularity, no boundedness):** $0 \le f(2) \le 2$, $(f(x)-1)(f(\frac{x}{x-1})-1) \le 1$ for all $x \neq 1$, and $0 \le f(1) \le 2$ whenever $f(0) > 0$.

## Repository Structure

- `docs/01_candidate_survey_and_verification.md` — Survey of 18 candidate problems, accessibility scores, and deep literature verification record.
- `docs/02_learning_guide.md` — Calculus I–III accessible guide to the problem statement and known theorems.
- `docs/03_paper.md` — Complete mathematical paper with proofs and honest novelty assessment.
- `scripts/explore_as.py` — Initial numerical exploration over 40+ candidate functions.
- `scripts/check_smooth.py` — Numerical verification of smooth and piecewise-linear families.
- `lean/AlzerSalinas.lean` — Lean 4 (`v4.37.1`) + Mathlib (`v4.37.1`) formal verification of all theorems.

## Reproducibility

### Python exploration
```bash
python scripts/explore_as.py
python scripts/check_smooth.py
```

### Lean 4 verification
```bash
cd lean
lake build AlzerSalinas
```
