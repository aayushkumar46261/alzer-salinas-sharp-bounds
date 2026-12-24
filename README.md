# Sharp Global Bounds and Rational Exclusion for the Alzer–Salinas Functional Inequality

Complete elementary proofs, context, numerical exploration, and **Lean 4 + Mathlib (`v4.37.1`)** formal verification for the **Alzer–Salinas functional inequality (AS)**:

$$
f(x)f(y) - f(xy) \le f(x) + f(y) - f(x+y) \qquad (x, y \in \mathbb{R}).
$$

## Background & Attribution

- **Original problem:** H. Alzer and L. C. Salinas, *On the Functional Inequality $f(x)f(y)-f(xy)\le f(x)+f(y)-f(x+y)$*, Comput. Methods Funct. Theory **20** (2020), 623–627. DOI: [`10.1007/s40315-020-00327-8`](https://doi.org/10.1007/s40315-020-00327-8). *(1 citation across OpenAlex, Semantic Scholar, and Crossref as of Dec 22, 2026.)*
- **Prior bounds:** W. Fechner, *On a Functional Inequality of Alzer and Salinas*, Comput. Methods Funct. Theory **23** (2023), 557–562 (online 2022). DOI: [`10.1007/s40315-022-00473-1`](https://doi.org/10.1007/s40315-022-00473-1). *(0 citations across OpenAlex, Semantic Scholar, and Crossref as of Dec 22, 2026.)*
  - **Already proved by Fechner (2022/2023)** *(independently reproved & Lean-verified here)*: upper bound $f(x) \le 2$ on $\mathbb{R}$, lower bound $f(x) \ge -1$ on $(0, \infty)$ (and **$-6$ on $\mathbb{R}$** under mild regularity such as finite limits at $\pm 4$), and the universal strip $[2 - \sqrt{2}, \sqrt{2}]$.

## Main Results (Verified in Lean 4 + Mathlib, Zero `sorry`, Zero Custom Axioms)

1. **Doubling-Orbit Blowup Lemma** (`blowup_of_lt_neg_one`): If $f(0) > 0$ and $f(x_0) < -1$, then

   $$
   f(2^n x_0) \le -1 - 3^n\bigl(-1 - f(x_0)\bigr) \qquad \text{for all } n \in \mathbb{N}.
   $$

2. **Eventual-Tail Sharp Global Range `[-1, 2]`** (`global_range_of_bddBelow_tail`): If $f(0) > 0$ and $f$ is bounded below **only on $[a, \infty)$ for some arbitrary $a \in \mathbb{R}$** (equivalently $\liminf_{x\to+\infty} f(x) > -\infty$, with no continuity, differentiability, or assumptions on $(-\infty, a)$), then

   $$
   -1 \le f(x) \le 2 \qquad \text{for all } x \in \mathbb{R},
   $$

   improving Fechner's global lower bound on $\mathbb{R}$ from **$-6$ to $-1$**.
3. **Exact Sharpness — Extremal Step Family** (`step_satisfiesAS_iff`): For any $a \in \mathbb{R}$,

   $$
   f_a(x) := \begin{cases} a & \text{if } x < 0, \\ 2 & \text{if } x \ge 0 \end{cases}
   $$

   satisfies (AS) on all of $\mathbb{R}$ **if and only if** $-1 \le a \le 2$. Setting $a = -1$ simultaneously attains both sharp bounds $-1$ and $2$.
4. **Rigid Attainment & Rational Exclusion on $\mathbb{Q}_{>0}$** (`eq_neg_one_forces_int_multiples`, `gt_neg_one_at_pos_rat`): Under tail boundedness below and $f(0) > 0$, any $x_0$ with $f(x_0) = -1$ forces $f(m x_0) = -1$ and $f(m x_0^2) = 2$ for every integer $m \ge 1$. Consequently, **$f(p/q) > -1$ for all positive rationals $p/q \in \mathbb{Q}_{>0}$**.

### Supporting Results

- **Unconditional bounds** (`range_at_two`, `hyperbola_bound`, `range_at_one_of_f_zero_pos`): $0 \le f(2) \le 2$, $\bigl(f(x) - 1\bigr)\bigl(f(\frac{x}{x-1}) - 1\bigr) \le 1$ for all $x \neq 1$, and $0 \le f(1) \le 2$ whenever $f(0) > 0$.
- **Explicit families** (`AlzerSalinas.Families`): submultiplicative-shift criterion, two-parameter real-analytic family $f_{a,b}(x) = 1 + \frac{a + bx^2}{1 + x^2}$ ($a, b \in [0, 1]$), convex non-trivial solutions $|x|$ and $\max(x, 0)$ with $f(0) = 0$, and sharp clipped families $\min(|x|, c)$ and $\min(\max(x, 0), c)$ iff $0 \le c \le 2$.

> **Read the paper:** **[`paper/main.pdf`](paper/main.pdf)** (typeset `amsart` LaTeX PDF) · [`paper/main.tex`](paper/main.tex) (LaTeX source) · [`paper/references.bib`](paper/references.bib) (BibTeX)  
> **Learning guide:** **[`docs/learning_guide.md`](docs/learning_guide.md)** (Calculus I–III accessible guide)

## Repository Structure

```text
.
├── LICENSE
├── README.md
├── docs/
│   └── learning_guide.md                         # Calculus I–III accessible learning guide
├── paper/
│   ├── main.pdf                                  # Typeset LaTeX PDF (compiled with Tectonic)
│   ├── main.tex                                  # Complete amsart LaTeX source
│   └── references.bib                            # BibTeX bibliography
├── lean/
│   ├── lean-toolchain                            # leanprover/lean4:v4.37.1
│   ├── lakefile.toml                             # Mathlib v4.37.1 configuration
│   ├── lake-manifest.json                        # Pinned dependency manifest
│   ├── AlzerSalinas.lean                         # Root module re-exporting all proofs
│   ├── Audit.lean                                # #print axioms verification script
│   └── AlzerSalinas/
│       ├── Defs.lean                             # Definition, bounds at 0, unconditional bounds
│       ├── GlobalBounds.lean                     # Main theorems (blowup, [-1,2], step, Q_+)
│       └── Families.lean                         # Strip, rational C^∞, |x|, clipped families
└── scripts/
    ├── explore_as.py                             # Initial numerical scan (40+ functions)
    ├── check_smooth.py                           # Smooth & piecewise-linear checks
    └── improve_search.py                         # Asymmetric & continuous lower-bound checks
```

## Reproducibility

### Lean 4 Formal Verification
```bash
cd lean
lake build AlzerSalinas
lake env lean Audit.lean
```
All audited theorems depend only on the three standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

### Python Exploration
```bash
python scripts/explore_as.py
python scripts/check_smooth.py
python scripts/improve_search.py
```

## License

MIT License — see [LICENSE](LICENSE).
