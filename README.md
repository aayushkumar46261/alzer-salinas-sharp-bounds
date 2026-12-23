# Alzer–Salinas Functional Inequality Research Repository

Investigation, elementary proofs, numerical exploration, and Lean 4 + Mathlib formal verification for the **Alzer–Salinas functional inequality**:

$$f(x)f(y) - f(xy) \le f(x) + f(y) - f(x+y) \qquad (x, y \in \mathbb{R}).$$

## Original Sources

- H. Alzer and L. C. Salinas, *On the Functional Inequality $f(x)f(y)-f(xy)\le f(x)+f(y)-f(x+y)$*, Comput. Methods Funct. Theory **20** (2020), 623–627. DOI: `10.1007/s40315-020-00327-8`. (1 citation across OpenAlex, Semantic Scholar, Crossref as of Dec 22, 2026.)
- W. Fechner, *On a Functional Inequality of Alzer and Salinas*, Comput. Methods Funct. Theory **23** (2023), 557–562. DOI: `10.1007/s40315-022-00473-1`. (0 citations across OpenAlex, Semantic Scholar, Crossref as of Dec 22, 2026.)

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
