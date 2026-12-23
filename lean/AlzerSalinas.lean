import AlzerSalinas.Defs
import AlzerSalinas.GlobalBounds
import AlzerSalinas.Families

/-!
# Root Module: Sharp Global Bounds for the Alzer–Salinas Functional Inequality

Re-exports all formally verified modules:
- `AlzerSalinas.Defs`: definition `SatisfiesAS`, shifted form, bounds at `0`, upper bound `≤ 2`,
  classical solutions, and unconditional hyperbola/pointwise bounds (`f 2`, `f 1`, hyperbola).
- `AlzerSalinas.GlobalBounds`: **main theorems** — doubling-orbit blowup lemma, eventual-tail
  sharp global range `[-1, 2]`, extremal step family `f_a`, rigid attainment of `-1`, and
  rational exclusion `-1 < f (p / q)` on `ℚ_{>0}`.
- `AlzerSalinas.Families`: submultiplicative-shift criterion, universal strip (Fechner),
  two-parameter real-analytic family `1 + (a + b x^2) / (1 + x^2)`, `|x|`, `max x 0`, and
  sharp clipped families `min |x| c` and `min (max x 0) c`.
-/
