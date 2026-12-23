import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions, Preliminaries, and Unconditional Bounds

Core definition of the Alzer–Salinas functional inequality
  `f x * f y - f (x * y) ≤ f x + f y - f (x + y)` for all `x y : ℝ`,
its shifted reformulation via `g x = f x - 1`, classical solutions,
universal bounds at `0`, the upper bound `f x ≤ 2` (due to Fechner 2022/2023),
and unconditional hyperbola/pointwise bounds requiring no regularity or boundedness.

References:
- H. Alzer and L. C. Salinas, *Comput. Methods Funct. Theory* **20** (2020), 623–627.
- W. Fechner, *Comput. Methods Funct. Theory* **23** (2023), 557–562 (online 2022).
-/

namespace AlzerSalinas

/-- A function `f : ℝ → ℝ` satisfies the Alzer–Salinas functional inequality (AS). -/
def SatisfiesAS (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f x * f y - f (x * y) ≤ f x + f y - f (x + y)

/-- Shifted formulation: setting `g x = f x - 1`, (AS) is equivalent to
`g x * g y + g (x + y) - g (x * y) ≤ 1` for all `x y : ℝ`. -/
theorem satisfiesAS_iff_shifted (f : ℝ → ℝ) :
    SatisfiesAS f ↔
      ∀ x y : ℝ, (f x - 1) * (f y - 1) + (f (x + y) - 1) - (f (x * y) - 1) ≤ 1 := by
  constructor <;> intro h x y <;> have := h x y <;> linarith

/-! ## Universal Pointwise Bounds at `0` and Upper Bound (Fechner 2022/2023) -/

/-- Every solution satisfies `0 ≤ f 0` (no regularity assumed). -/
theorem zero_le_f_zero {f : ℝ → ℝ} (hf : SatisfiesAS f) : 0 ≤ f 0 := by
  have h := hf 0 0
  simp only [mul_zero, add_zero] at h
  nlinarith

/-- Every solution satisfies `f 0 ≤ 2` (no regularity assumed). -/
theorem f_zero_le_two {f : ℝ → ℝ} (hf : SatisfiesAS f) : f 0 ≤ 2 := by
  have h := hf 0 0
  simp only [mul_zero, add_zero] at h
  nlinarith

/-- Upper bound (known to Fechner 2022/2023): if `0 < f 0`, then `f x ≤ 2`
for every `x : ℝ` with no regularity assumption. -/
theorem le_two_of_f_zero_pos {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0) (x : ℝ) :
    f x ≤ 2 := by
  have h := hf x 0
  simp only [mul_zero, add_zero] at h
  nlinarith

/-! ## Classical Solutions -/

theorem zero_satisfiesAS : SatisfiesAS (fun _ => 0) := by
  intro x y; norm_num

theorem id_satisfiesAS : SatisfiesAS (fun x => x) := by
  intro x y; linarith

theorem constant_satisfiesAS_iff (c : ℝ) :
    SatisfiesAS (fun _ => c) ↔ 0 ≤ c ∧ c ≤ 2 := by
  constructor
  · intro h
    exact ⟨zero_le_f_zero h, f_zero_le_two h⟩
  · rintro ⟨hc0, hc2⟩ x y
    nlinarith

/-! ## Unconditional Hyperbola and Pointwise Bounds -/

/-- For any solution of (AS) (no regularity, no boundedness), `0 ≤ f 2 ≤ 2`,
since `2 * 2 = 2 + 2 = 4` cancels `f 4`. -/
theorem range_at_two {f : ℝ → ℝ} (hf : SatisfiesAS f) : 0 ≤ f 2 ∧ f 2 ≤ 2 := by
  have h := hf 2 2
  have h4 : (2 : ℝ) * 2 = 2 + 2 := by norm_num
  rw [h4] at h
  constructor <;> nlinarith

/-- Unconditional hyperbola inequality: for any solution of (AS) and any `x ≠ 1`,
`(f x - 1) * (f (x / (x - 1)) - 1) ≤ 1`, since `x * y = x + y` cancels `f (x * y)`. -/
theorem hyperbola_bound {f : ℝ → ℝ} (hf : SatisfiesAS f) {x : ℝ} (hx : x ≠ 1) :
    (f x - 1) * (f (x / (x - 1)) - 1) ≤ 1 := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have heq : x * (x / (x - 1)) = x + x / (x - 1) := by
    field_simp [hsub]
    ring
  have h := hf x (x / (x - 1))
  rw [heq] at h
  nlinarith

/-- If `0 < f 0`, then `0 ≤ f 1 ≤ 2` with no boundedness or regularity assumption. -/
theorem range_at_one_of_f_zero_pos {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0) :
    0 ≤ f 1 ∧ f 1 ≤ 2 := by
  have h1 := hf 1 1
  simp only [mul_one] at h1
  have h2lo : 0 ≤ f 2 := (range_at_two hf).1
  have h1hi : f 1 ≤ 2 := le_two_of_f_zero_pos hf h0 1
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h11] at h1
  constructor <;> nlinarith

end AlzerSalinas
