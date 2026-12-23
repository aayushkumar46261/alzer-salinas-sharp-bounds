import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Formal Verification of Structural Results and Explicit Families
# for the Alzer–Salinas Functional Inequality

We formalize the Alzer–Salinas functional inequality:
  `f x * f y - f (x * y) ≤ f x + f y - f (x + y)` for all `x y : ℝ`.

Source:
- H. Alzer and L. C. Salinas, *Comput. Methods Funct. Theory* 20 (2020), 623–627.
- W. Fechner, *Comput. Methods Funct. Theory* 23 (2023), 557–562.
-/

namespace AlzerSalinas

/-- The Alzer–Salinas functional inequality on `ℝ`. -/
def SatisfiesAS (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f x * f y - f (x * y) ≤ f x + f y - f (x + y)

/-- Equivalent shifted formulation via `g x = f x - 1`. -/
theorem satisfiesAS_iff_shifted (f : ℝ → ℝ) :
    SatisfiesAS f ↔
      ∀ x y : ℝ, (f x - 1) * (f y - 1) + (f (x + y) - 1) - (f (x * y) - 1) ≤ 1 := by
  constructor <;> intro h x y <;> have := h x y <;> linarith

/-! ## 1. Universal Pointwise Bounds (No Regularity Assumed) -/

theorem zero_le_f_zero {f : ℝ → ℝ} (hf : SatisfiesAS f) : 0 ≤ f 0 := by
  have h := hf 0 0
  simp only [mul_zero, add_zero] at h
  nlinarith

theorem f_zero_le_two {f : ℝ → ℝ} (hf : SatisfiesAS f) : f 0 ≤ 2 := by
  have h := hf 0 0
  simp only [mul_zero, add_zero] at h
  nlinarith

/-- If `f 0 > 0`, then `f x ≤ 2` for every `x : ℝ` with NO regularity assumption. -/
theorem le_two_of_f_zero_pos {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0) (x : ℝ) :
    f x ≤ 2 := by
  have h := hf x 0
  simp only [mul_zero, add_zero] at h
  nlinarith

/-! ## 2. Classical Solutions -/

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

/-! ## 3. Submultiplicative-Shift Theorem and Smooth Rational Families -/

/-- If `h : ℝ → ℝ` satisfies `h x ≤ 1` and `h x * h y ≤ h (x * y)` for all `x, y`,
then `f x = 1 + h x` satisfies the Alzer–Salinas inequality. -/
theorem satisfiesAS_of_submultiplicative_shift {h : ℝ → ℝ}
    (h_le : ∀ x : ℝ, h x ≤ 1)
    (h_sub : ∀ x y : ℝ, h x * h y ≤ h (x * y)) :
    SatisfiesAS (fun x => 1 + h x) := by
  rw [satisfiesAS_iff_shifted]
  intro x y
  have h1 := h_sub x y
  have h2 := h_le (x + y)
  linarith

/-- Every arbitrary function `f : ℝ → [1 - M, 1 + M]` with `0 ≤ M` and `M^2 + 2*M ≤ 1`
(in particular `M = √2 - 1`) satisfies (AS) with NO regularity assumption. -/
theorem satisfiesAS_of_mem_strip {f : ℝ → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : M ^ 2 + 2 * M ≤ 1)
    (hlo : ∀ x : ℝ, 1 - M ≤ f x)
    (hhi : ∀ x : ℝ, f x ≤ 1 + M) :
    SatisfiesAS f := by
  rw [satisfiesAS_iff_shifted]
  intro x y
  have hax : |f x - 1| ≤ M := by
    rw [abs_le]; constructor <;> linarith [hlo x, hhi x]
  have hay : |f y - 1| ≤ M := by
    rw [abs_le]; constructor <;> linarith [hlo y, hhi y]
  have hprod : (f x - 1) * (f y - 1) ≤ M ^ 2 := by
    have := mul_le_mul hax hay (abs_nonneg _) hM0
    calc (f x - 1) * (f y - 1)
        ≤ |(f x - 1) * (f y - 1)| := le_abs_self _
      _ = |f x - 1| * |f y - 1| := abs_mul _ _
      _ ≤ M * M := this
      _ = M ^ 2 := by ring
  have hadd : f (x + y) - 1 ≤ M := by linarith [hhi (x + y)]
  have hmul : -(f (x * y) - 1) ≤ M := by linarith [hlo (x * y)]
  linarith

/-- Two-parameter `C^∞` real-analytic bounded family:
`f_{a,b}(x) = 1 + (a + b * x^2) / (1 + x^2)` satisfies (AS) for all `a, b ∈ [0, 1]`. -/
theorem rational_family_satisfiesAS {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    SatisfiesAS (fun x => 1 + (a + b * x ^ 2) / (1 + x ^ 2)) := by
  apply satisfiesAS_of_submultiplicative_shift
  · intro x
    have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [div_le_one hpos]
    nlinarith [sq_nonneg x]
  · intro x y
    have hpx : 0 < 1 + x ^ 2 := by positivity
    have hpy : 0 < 1 + y ^ 2 := by positivity
    have hpxy : 0 < 1 + (x * y) ^ 2 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hpx hpy) hpxy]
    have hu : 0 ≤ x ^ 2 := sq_nonneg x
    have hv : 0 ≤ y ^ 2 := sq_nonneg y
    have hdiff :
        (a + b * (x * y) ^ 2) * ((1 + x ^ 2) * (1 + y ^ 2)) -
          (a + b * x ^ 2) * (a + b * y ^ 2) * (1 + (x * y) ^ 2) =
        a * (1 - a) * (1 + x ^ 2 * y ^ 2) +
          b * (1 - b) * (x ^ 2 * y ^ 2) * (1 + x ^ 2 * y ^ 2) +
          (a * (1 - b) + b * (1 - a) * (x ^ 2 * y ^ 2)) * (x ^ 2 + y ^ 2) := by
      ring
    have hnn :
        0 ≤ a * (1 - a) * (1 + x ^ 2 * y ^ 2) +
          b * (1 - b) * (x ^ 2 * y ^ 2) * (1 + x ^ 2 * y ^ 2) +
          (a * (1 - b) + b * (1 - a) * (x ^ 2 * y ^ 2)) * (x ^ 2 + y ^ 2) := by
      positivity
    linarith

/-- Concrete instance `f₁(x) = 1 + x^2 / (1 + x^2)` is non-constant with `f₁(0) = 1`. -/
theorem f1_satisfiesAS : SatisfiesAS (fun x => 1 + x ^ 2 / (1 + x ^ 2)) := by
  simpa using rational_family_satisfiesAS (a := 0) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete instance `f₂(x) = 1 + 1 / (1 + x^2)` is non-constant with `f₂(0) = 2`. -/
theorem f2_satisfiesAS : SatisfiesAS (fun x => 1 + 1 / (1 + x ^ 2)) := by
  simpa using rational_family_satisfiesAS (a := 1) (b := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## 4. Continuous Non-Trivial Solutions with `f(0) = 0` (Without Differentiability at 0) -/

/-- `f(x) = |x|` satisfies (AS): continuous, convex, `f(0) = 0`, non-trivial. -/
theorem abs_satisfiesAS : SatisfiesAS (fun x => |x|) := by
  intro x y
  dsimp only
  rw [abs_mul]
  linarith [abs_add_le x y]

/-- `f(x) = max(x, 0)` satisfies (AS): continuous, convex, `f(0) = 0`, non-trivial. -/
theorem pos_part_satisfiesAS : SatisfiesAS (fun x => max x 0) := by
  intro x y
  dsimp only
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := mul_nonneg hx hy
    have hsum : 0 ≤ x + y := add_nonneg hx hy
    simp only [max_eq_left hx, max_eq_left hy, max_eq_left hxy, max_eq_left hsum]
    linarith
  · push Not at hy
    have hxy : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hy.le
    simp only [max_eq_left hx, max_eq_right hy.le, max_eq_right hxy]
    have hle : max (x + y) 0 ≤ x := max_le (by linarith) hx
    linarith
  · push Not at hx
    have hxy : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le hy
    simp only [max_eq_right hx.le, max_eq_left hy, max_eq_right hxy]
    have hle : max (x + y) 0 ≤ y := max_le (by linarith) hy
    linarith
  · push Not at hx hy
    have hxy : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos hx.le hy.le
    have hsum : x + y ≤ 0 := by linarith
    simp only [max_eq_right hx.le, max_eq_right hy.le, max_eq_left hxy, max_eq_right hsum]
    linarith

/-- Clipped absolute value `h_c(x) = min(|x|, c)` satisfies (AS) iff `0 ≤ c ≤ 2`. -/
theorem clipped_abs_satisfiesAS_iff (c : ℝ) :
    SatisfiesAS (fun x => min |x| c) ↔ 0 ≤ c ∧ c ≤ 2 := by
  constructor
  · intro h
    have h0 := h 0 0
    simp only [abs_zero, mul_zero, add_zero] at h0
    have hc0 : 0 ≤ c := by
      by_contra hneg
      push Not at hneg
      have hm : min (0 : ℝ) c = c := min_eq_right hneg.le
      rw [hm] at h0
      nlinarith
    have hc2 : c ≤ 2 := by
      have hc := h c c
      dsimp only at hc
      have habs : |c| = c := abs_of_nonneg hc0
      have hsq : min |c * c| c = min (c * c) c := by
        rw [abs_of_nonneg (mul_nonneg hc0 hc0)]
      have h2c : min |c + c| c = c := by
        rw [abs_of_nonneg (by linarith : 0 ≤ c + c)]
        exact min_eq_right (by linarith)
      rw [habs, min_self, hsq, h2c] at hc
      by_contra hgt
      push Not at hgt
      have hcsq : c ≤ c * c := by nlinarith
      rw [min_eq_right hcsq] at hc
      nlinarith
    exact ⟨hc0, hc2⟩
  · rintro ⟨hc0, hc2⟩ x y
    dsimp only
    have hsub : min |x + y| c ≤ min |x| c + min |y| c := by
      have htri : |x + y| ≤ |x| + |y| := abs_add_le x y
      by_cases hx : |x| ≤ c <;> by_cases hy : |y| ≤ c
      · rw [min_eq_left hx, min_eq_left hy]
        exact le_trans (min_le_left _ _) htri
      · push Not at hy
        rw [min_eq_left hx, min_eq_right hy.le]
        exact le_trans (min_le_right _ _) (by linarith [abs_nonneg x])
      · push Not at hx
        rw [min_eq_right hx.le, min_eq_left hy]
        exact le_trans (min_le_right _ _) (by linarith [abs_nonneg y])
      · push Not at hx hy
        rw [min_eq_right hx.le, min_eq_right hy.le]
        exact le_trans (min_le_right _ _) (by linarith)
    by_cases hx : |x| ≤ c <;> by_cases hy : |y| ≤ c
    · rw [min_eq_left hx, min_eq_left hy]
      by_cases hxy : |x * y| ≤ c
      · rw [min_eq_left hxy, abs_mul]
        rw [min_eq_left hx, min_eq_left hy] at hsub
        linarith
      · push Not at hxy
        rw [min_eq_right hxy.le]
        have hsum_le : min |x + y| c ≤ c := min_le_right _ _
        have hprod : |x| * |y| ≤ |x| + |y| := by
          have hx0 : 0 ≤ |x| := abs_nonneg x
          have hy0 : 0 ≤ |y| := abs_nonneg y
          nlinarith
        linarith
    · push Not at hy
      rw [min_eq_right hy.le]
      have hsum_le : min |x + y| c ≤ c := min_le_right _ _
      by_cases hc1 : c ≤ 1
      · have hm0 : 0 ≤ min |x * y| c := le_min (abs_nonneg _) hc0
        have hmx : 0 ≤ min |x| c := le_min (abs_nonneg _) hc0
        nlinarith
      · push Not at hc1
        have hle_xy : min |x| c ≤ min |x * y| c := by
          apply min_le_min _ (le_refl c)
          rw [abs_mul]
          calc |x| = |x| * 1 := by ring
            _ ≤ |x| * |y| := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)
        have hmx : 0 ≤ min |x| c := le_min (abs_nonneg _) hc0
        nlinarith
    · push Not at hx
      rw [min_eq_right hx.le]
      have hsum_le : min |x + y| c ≤ c := min_le_right _ _
      by_cases hc1 : c ≤ 1
      · have hm0 : 0 ≤ min |x * y| c := le_min (abs_nonneg _) hc0
        have hmy : 0 ≤ min |y| c := le_min (abs_nonneg _) hc0
        nlinarith
      · push Not at hc1
        have hle_xy : min |y| c ≤ min |x * y| c := by
          apply min_le_min _ (le_refl c)
          rw [abs_mul]
          calc |y| = 1 * |y| := by ring
            _ ≤ |x| * |y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y)
        have hmy : 0 ≤ min |y| c := le_min (abs_nonneg _) hc0
        nlinarith
    · push Not at hx hy
      rw [min_eq_right hx.le, min_eq_right hy.le]
      have hsum_le : min |x + y| c ≤ c := min_le_right _ _
      by_cases hc1 : c ≤ 1
      · have hm0 : 0 ≤ min |x * y| c := le_min (abs_nonneg _) hc0
        nlinarith
      · push Not at hc1
        have hxy_ge : c ≤ |x * y| := by
          rw [abs_mul]
          nlinarith
        rw [min_eq_right hxy_ge]
        nlinarith

/-- Clipped positive part `p_c(x) = min(max(x, 0), c)` satisfies (AS) iff `0 ≤ c ≤ 2`. -/
theorem clipped_pos_part_satisfiesAS_iff (c : ℝ) :
    SatisfiesAS (fun x => min (max x 0) c) ↔ 0 ≤ c ∧ c ≤ 2 := by
  constructor
  · intro h
    have h0 := h 0 0
    simp only [max_self, mul_zero, add_zero] at h0
    have hc0 : 0 ≤ c := by
      by_contra hneg
      push Not at hneg
      rw [min_eq_right hneg.le] at h0
      nlinarith
    have hc2 : c ≤ 2 := by
      have hc := h c c
      dsimp only at hc
      have hm : max c 0 = c := max_eq_left hc0
      have hsq : max (c * c) 0 = c * c := max_eq_left (mul_nonneg hc0 hc0)
      have h2c : max (c + c) 0 = c + c := max_eq_left (by linarith)
      rw [hm, min_self, hsq, h2c, min_eq_right (by linarith : c ≤ c + c)] at hc
      by_contra hgt
      push Not at hgt
      have hcsq : c ≤ c * c := by nlinarith
      rw [min_eq_right hcsq] at hc
      nlinarith
    exact ⟨hc0, hc2⟩
  · rintro ⟨hc0, hc2⟩ x y
    dsimp only
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · have hclip := (clipped_abs_satisfiesAS_iff c).mpr ⟨hc0, hc2⟩ x y
      dsimp only at hclip
      rw [abs_of_nonneg hx, abs_of_nonneg hy,
        abs_of_nonneg (mul_nonneg hx hy), abs_of_nonneg (add_nonneg hx hy)] at hclip
      rw [max_eq_left hx, max_eq_left hy,
        max_eq_left (mul_nonneg hx hy), max_eq_left (add_nonneg hx hy)]
      exact hclip
    · push Not at hy
      have hxy : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hy.le
      rw [max_eq_right hy.le, min_eq_left hc0, max_eq_right hxy, min_eq_left hc0]
      have hle : min (max (x + y) 0) c ≤ min (max x 0) c :=
        min_le_min (max_le_max (by linarith) (le_refl 0)) (le_refl c)
      linarith
    · push Not at hx
      have hxy : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le hy
      rw [max_eq_right hx.le, min_eq_left hc0, max_eq_right hxy, min_eq_left hc0]
      have hle : min (max (x + y) 0) c ≤ min (max y 0) c :=
        min_le_min (max_le_max (by linarith) (le_refl 0)) (le_refl c)
      linarith
    · push Not at hx hy
      have hsum : x + y ≤ 0 := by linarith
      rw [max_eq_right hx.le, max_eq_right hy.le, max_eq_right hsum, min_eq_left hc0]
      have hm : 0 ≤ min (max (x * y) 0) c := le_min (le_max_right _ _) hc0
      linarith

/-! ## 5. Exact Sharp Global Range `[-1, 2]` for Bounded-Below Solutions with `f(0) > 0` -/

/-- If `f` satisfies (AS) with `f 0 > 0` and takes a value `f x₀ < -1`, then along the
doubling orbit `2^n * x₀` it diverges to `-∞` at least exponentially fast:
`f (2^n * x₀) ≤ -1 - 3^n * (-1 - f x₀)` for all `n : ℕ`. -/
theorem blowup_of_lt_neg_one {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (x₀ : ℝ) (hx₀ : f x₀ < -1) :
    ∀ n : ℕ, f ((2 : ℝ) ^ n * x₀) ≤ -1 - (3 : ℝ) ^ n * (-1 - f x₀) := by
  intro n
  have hε : 0 < -1 - f x₀ := by linarith
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    linarith
  | succ k ih =>
    have hstep := hf ((2 : ℝ) ^ k * x₀) ((2 : ℝ) ^ k * x₀)
    have hsq_le : f (((2 : ℝ) ^ k * x₀) * ((2 : ℝ) ^ k * x₀)) ≤ 2 :=
      le_two_of_f_zero_pos hf h0 _
    have hpow : (2 : ℝ) ^ k * x₀ + (2 : ℝ) ^ k * x₀ = (2 : ℝ) ^ (k + 1) * x₀ := by ring
    rw [hpow] at hstep
    have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ k * (-1 - f x₀) := by positivity
    have h3next : (3 : ℝ) ^ (k + 1) * (-1 - f x₀) = 3 * ((3 : ℝ) ^ k * (-1 - f x₀)) := by ring
    rw [h3next]
    nlinarith

/-- **Sharp Global Lower Bound:** Every bounded-below solution of (AS) with `f 0 > 0`
satisfies `-1 ≤ f x` for all `x : ℝ` (with NO regularity assumption whatsoever). -/
theorem neg_one_le_of_bddBelow {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (hbdd : ∃ L : ℝ, ∀ x : ℝ, L ≤ f x) (x : ℝ) : -1 ≤ f x := by
  obtain ⟨L, hL⟩ := hbdd
  by_contra hlt
  push Not at hlt
  set ε : ℝ := -1 - f x with hε_def
  have hε : 0 < ε := by linarith
  have hblow := blowup_of_lt_neg_one hf h0 x hlt
  -- Choose `n : ℕ` so that `3^n * ε > -1 - L`, contradicting `L ≤ f (2^n * x)`.
  obtain ⟨n, hn⟩ := exists_nat_gt ((-1 - L) / ε)
  have h3gt : (n : ℝ) ≤ (3 : ℝ) ^ n := by
    have aux : ∀ m : ℕ, (m : ℝ) ≤ (3 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ k ih =>
        push_cast
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
        have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
        linarith
    exact aux n
  have hmul : -1 - L < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hbn := hblow n
  have hLn := hL ((2 : ℝ) ^ n * x)
  nlinarith

/-- **Exact Global Range:** Every bounded-below solution of (AS) with `f 0 > 0`
takes all values in `[-1, 2]`. -/
theorem global_range_of_bddBelow {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (hbdd : ∃ L : ℝ, ∀ x : ℝ, L ≤ f x) (x : ℝ) : -1 ≤ f x ∧ f x ≤ 2 :=
  ⟨neg_one_le_of_bddBelow hf h0 hbdd x, le_two_of_f_zero_pos hf h0 x⟩

/-- **Sharpness / Extremal Step Family:** For any `a : ℝ`, the step function
`f_a(x) = if x < 0 then a else 2` satisfies (AS) on all of `ℝ` iff `-1 ≤ a ≤ 2`.
Taking `a = -1` simultaneously attains both sharp bounds `-1` and `2`. -/
theorem step_satisfiesAS_iff (a : ℝ) :
    SatisfiesAS (fun x => if x < 0 then a else 2) ↔ -1 ≤ a ∧ a ≤ 2 := by
  constructor
  · intro h
    have h1 := h (-1) (-1)
    dsimp only at h1
    have hm1 : (-1 : ℝ) < 0 := by norm_num
    have hpos : ¬((-1 : ℝ) * (-1) < 0) := by norm_num
    have hneg : (-1 : ℝ) + (-1) < 0 := by norm_num
    simp only [hm1, hpos, hneg, ↓reduceIte] at h1
    constructor <;> nlinarith
  · rintro ⟨ha1, ha2⟩ x y
    dsimp only
    by_cases hx : x < 0 <;> by_cases hy : y < 0
    · have hxy : ¬(x * y < 0) := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hx.le hy.le)
      have hsum : x + y < 0 := by linarith
      simp only [hx, hy, hxy, hsum, ↓reduceIte]
      nlinarith
    · push Not at hy
      have hxy : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le hy
      by_cases hy0 : y = 0
      · subst hy0
        have hnot0 : ¬((0 : ℝ) < 0) := lt_irrefl 0
        simp only [hx, hnot0, mul_zero, add_zero, ↓reduceIte]
        linarith
      · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
        have hxylt : x * y < 0 := mul_neg_of_neg_of_pos hx hypos
        simp only [hx, not_lt.mpr hy, hxylt, ↓reduceIte]
        split_ifs <;> linarith
    · push Not at hx
      have hxy : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hy.le
      by_cases hx0 : x = 0
      · subst hx0
        have hnot0 : ¬((0 : ℝ) < 0) := lt_irrefl 0
        simp only [hy, hnot0, zero_mul, zero_add, ↓reduceIte]
        linarith
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hxylt : x * y < 0 := mul_neg_of_pos_of_neg hxpos hy
        simp only [not_lt.mpr hx, hy, hxylt, ↓reduceIte]
        split_ifs <;> linarith
    · push Not at hx hy
      have hxy : ¬(x * y < 0) := not_lt.mpr (mul_nonneg hx hy)
      have hsum : ¬(x + y < 0) := not_lt.mpr (add_nonneg hx hy)
      simp only [not_lt.mpr hx, not_lt.mpr hy, hxy, hsum, ↓reduceIte]
      norm_num

/-- **Exact Global Range (Half-Line Hypothesis!):** If `f` satisfies (AS) with `f 0 > 0`
and is bounded below ONLY on `(0, ∞)` (NO assumption whatsoever on `(-∞, 0)`!), then
`-1 ≤ f x ≤ 2` for ALL `x : ℝ`. -/
theorem neg_one_le_of_bddBelow_pos {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (hbdd : ∃ L : ℝ, ∀ x : ℝ, 0 < x → L ≤ f x) (x : ℝ) : -1 ≤ f x := by
  obtain ⟨L, hL⟩ := hbdd
  -- Step 1: `-1 ≤ f t` for every `t > 0` (doubling orbit stays in `(0, ∞)`).
  have hpos : ∀ t : ℝ, 0 < t → -1 ≤ f t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    set ε : ℝ := -1 - f t with hε_def
    have hε : 0 < ε := by linarith
    have hblow := blowup_of_lt_neg_one hf h0 t hlt
    obtain ⟨n, hn⟩ := exists_nat_gt ((-1 - L) / ε)
    have h3gt : (n : ℝ) ≤ (3 : ℝ) ^ n := by
      have aux : ∀ m : ℕ, (m : ℝ) ≤ (3 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ k ih =>
          push_cast
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
          have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
          linarith
      exact aux n
    have hmul : -1 - L < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    have hbn := hblow n
    have h2pos : 0 < (2 : ℝ) ^ n * t := mul_pos (by positivity) ht
    have hLn := hL ((2 : ℝ) ^ n * t) h2pos
    nlinarith
  -- Step 2: deduce `-1 ≤ f x` for `x = 0` and `x < 0`.
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · -- Case `x < 0`: evaluate (AS) at `(2^n, x)` for large `n`.
    by_contra hlt
    push Not at hlt
    set ε : ℝ := -1 - f x with hε_def
    have hε : 0 < ε := by linarith
    have hblow := blowup_of_lt_neg_one hf h0 x hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (max (-x) ((3 + ε) / ε))
    have h2gt : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have aux : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ k ih =>
          push_cast
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
          linarith
      exact aux n
    have h3gt : (n : ℝ) ≤ (3 : ℝ) ^ n := by
      have aux : ∀ m : ℕ, (m : ℝ) ≤ (3 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ k ih =>
          push_cast
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
          have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
          linarith
      exact aux n
    have h2n_pos : 0 < (2 : ℝ) ^ n := by positivity
    have hsum_pos : 0 < (2 : ℝ) ^ n + x := by
      have : -x < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      linarith
    have hf_sum : -1 ≤ f ((2 : ℝ) ^ n + x) := hpos _ hsum_pos
    have hf_2n : f ((2 : ℝ) ^ n) ≤ 2 := le_two_of_f_zero_pos hf h0 _
    have hstep := hf ((2 : ℝ) ^ n) x
    have hprod_ge : 2 * f x ≤ f ((2 : ℝ) ^ n) * f x :=
      mul_le_mul_of_nonpos_right hf_2n (by linarith)
    have hbn := hblow n
    have h3mul : 3 + ε < (n : ℝ) * ε := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    nlinarith
  · linarith
  · exact hpos x hx

/-- **Sharp Global Range from Half-Line Boundedness:** Every solution of (AS) with `f 0 > 0`
that is bounded below on `(0, ∞)` satisfies `-1 ≤ f x ≤ 2` on ALL of `ℝ`. -/
theorem global_range_of_bddBelow_pos {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (hbdd : ∃ L : ℝ, ∀ x : ℝ, 0 < x → L ≤ f x) (x : ℝ) : -1 ≤ f x ∧ f x ≤ 2 :=
  ⟨neg_one_le_of_bddBelow_pos hf h0 hbdd x, le_two_of_f_zero_pos hf h0 x⟩

/-! ## 6. Unconditional Hyperbola & Pointwise Bounds (No Regularity, No Boundedness) -/

/-- For ANY solution of (AS) with NO hypotheses at all, `0 ≤ f 2 ≤ 2`
(since `2 * 2 = 2 + 2 = 4`, so `f 4` cancels completely). -/
theorem range_at_two {f : ℝ → ℝ} (hf : SatisfiesAS f) : 0 ≤ f 2 ∧ f 2 ≤ 2 := by
  have h := hf 2 2
  have h4 : (2 : ℝ) * 2 = 2 + 2 := by norm_num
  rw [h4] at h
  constructor <;> nlinarith

/-- Unconditional hyperbola inequality: for ANY solution of (AS) and ANY `x ≠ 1`,
`(f x - 1) * (f (x / (x - 1)) - 1) ≤ 1` (since `x * y = x + y` cancels `f (x * y)`). -/
theorem hyperbola_bound {f : ℝ → ℝ} (hf : SatisfiesAS f) {x : ℝ} (hx : x ≠ 1) :
    (f x - 1) * (f (x / (x - 1)) - 1) ≤ 1 := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have heq : x * (x / (x - 1)) = x + x / (x - 1) := by
    field_simp [hsub]
    ring
  have h := hf x (x / (x - 1))
  rw [heq] at h
  nlinarith

/-- If `f` satisfies (AS) with `f 0 > 0`, then `0 ≤ f 1 ≤ 2` with NO boundedness assumption. -/
theorem range_at_one_of_f_zero_pos {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0) :
    0 ≤ f 1 ∧ f 1 ≤ 2 := by
  have h1 := hf 1 1
  simp only [mul_one] at h1
  have h2lo : 0 ≤ f 2 := (range_at_two hf).1
  have h1hi : f 1 ≤ 2 := le_two_of_f_zero_pos hf h0 1
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h11] at h1
  constructor <;> nlinarith

/-- **Eventual-Tail Global Range:** It suffices that `f` is bounded below ONLY on `[a, ∞)`
for SOME arbitrary `a : ℝ` (e.g. `a = 10^100`, with NO assumption on `(-∞, a)` at all!).
If `SatisfiesAS f` and `0 < f 0`, then `-1 ≤ f x ∧ f x ≤ 2` for ALL `x : ℝ`. -/
theorem global_range_of_bddBelow_tail {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (hbdd : ∃ a L : ℝ, ∀ x : ℝ, a ≤ x → L ≤ f x) (x : ℝ) : -1 ≤ f x ∧ f x ≤ 2 := by
  obtain ⟨a, L, hL⟩ := hbdd
  -- Step 1: `-1 ≤ f t` for every `t > 0`, since `2^n * t ≥ a` for all large `n`.
  have hpos : ∀ t : ℝ, 0 < t → -1 ≤ f t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    set ε : ℝ := -1 - f t with hε_def
    have hε : 0 < ε := by linarith
    have hblow := blowup_of_lt_neg_one hf h0 t hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (max (a / t) ((-1 - L) / ε))
    have h2gt : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have aux : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ k ih =>
          push_cast
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
          linarith
      exact aux n
    have h3gt : (n : ℝ) ≤ (3 : ℝ) ^ n := by
      have aux : ∀ m : ℕ, (m : ℝ) ≤ (3 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ k ih =>
          push_cast
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
          have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
          linarith
      exact aux n
    have hge_a : a ≤ (2 : ℝ) ^ n * t := by
      have hat : a < (n : ℝ) * t := (div_lt_iff₀ ht).mp (lt_of_le_of_lt (le_max_left _ _) hn)
      have hnt : (n : ℝ) * t ≤ (2 : ℝ) ^ n * t := mul_le_mul_of_nonneg_right h2gt ht.le
      linarith
    have hLn : L ≤ f ((2 : ℝ) ^ n * t) := hL _ hge_a
    have hbn := hblow n
    have hmul : -1 - L < (n : ℝ) * ε := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    nlinarith
  -- Step 2: invoke the half-line theorem with `L = -1` on `(0, ∞)`.
  exact global_range_of_bddBelow_pos hf h0 ⟨-1, hpos⟩ x

/-- **Rational Exclusion of `-1` on `ℚ_{>0}`:** Under the exact same tail-boundedness
hypothesis, `f` can NEVER attain the lower bound `-1` at any positive rational `p / q`!
(In fact, any `x₀ > 0` with `f x₀ = -1` forces `f (m * x₀) = -1` and `f (m * x₀^2) = 2`
for all integers `m ≥ 2`.) -/
theorem eq_neg_one_forces_int_multiples {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (hbdd : ∃ a L : ℝ, ∀ x : ℝ, a ≤ x → L ≤ f x) {x₀ : ℝ} (hx₀ : f x₀ = -1) :
    ∀ m : ℕ, 1 ≤ m → f ((m : ℝ) * x₀) = -1 ∧ f ((m : ℝ) * x₀ ^ 2) = 2 := by
  have hr := global_range_of_bddBelow_tail hf h0 hbdd
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      -- For `m = 1`: we know `f x₀ = -1`; get `f (x₀^2) = 2` from `(x₀, x₀)`.
      have hsq := hf x₀ x₀
      have h2x_lo : -1 ≤ f (x₀ + x₀) := (hr (x₀ + x₀)).1
      have hsq_hi : f (x₀ * x₀) ≤ 2 := (hr (x₀ * x₀)).2
      have hsq_eq : f (x₀ ^ 2) = 2 := by
        have hx2 : x₀ ^ 2 = x₀ * x₀ := by ring
        rw [hx2]
        nlinarith
      refine ⟨by simpa using hx₀, by simpa using hsq_eq⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      obtain ⟨ih1, _⟩ := ih hk1
      have hstep := hf ((k : ℝ) * x₀) x₀
      have hlo : -1 ≤ f ((k : ℝ) * x₀ + x₀) := (hr _).1
      have hhi : f (((k : ℝ) * x₀) * x₀) ≤ 2 := (hr _).2
      have hsum_eq : (k : ℝ) * x₀ + x₀ = ((k + 1 : ℕ) : ℝ) * x₀ := by push_cast; ring
      have hmul_eq : ((k : ℝ) * x₀) * x₀ = (k : ℝ) * x₀ ^ 2 := by ring
      rw [ih1, hx₀, hsum_eq, hmul_eq] at hstep
      have hnext1 : f (((k + 1 : ℕ) : ℝ) * x₀) = -1 := by
        have hlo' : -1 ≤ f (((k + 1 : ℕ) : ℝ) * x₀) := (hr _).1
        have hhi' : f ((k : ℝ) * x₀ ^ 2) ≤ 2 := (hr _).2
        nlinarith
      -- Now evaluate at `((k+1) * x₀, x₀)` to get `f ((k+1) * x₀^2) = 2`.
      have hstep2 := hf (((k + 1 : ℕ) : ℝ) * x₀) x₀
      have hlo2 : -1 ≤ f (((k + 1 : ℕ) : ℝ) * x₀ + x₀) := (hr _).1
      have hhi2 : f ((((k + 1 : ℕ) : ℝ) * x₀) * x₀) ≤ 2 := (hr _).2
      have hmul2 : (((k + 1 : ℕ) : ℝ) * x₀) * x₀ = ((k + 1 : ℕ) : ℝ) * x₀ ^ 2 := by ring
      rw [hnext1, hx₀, hmul2] at hstep2
      have hnext2 : f (((k + 1 : ℕ) : ℝ) * x₀ ^ 2) = 2 := by
        have hhi2' : f (((k + 1 : ℕ) : ℝ) * x₀ ^ 2) ≤ 2 := (hr _).2
        nlinarith
      exact ⟨hnext1, hnext2⟩

/-- **Corollary:** Under tail boundedness below and `f 0 > 0`, `f (p / q) > -1` for ALL
positive integers `p, q ≥ 1`! -/
theorem gt_neg_one_at_pos_rat {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (hbdd : ∃ a L : ℝ, ∀ x : ℝ, a ≤ x → L ≤ f x) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    -1 < f ((p : ℝ) / (q : ℝ)) := by
  have hlo : -1 ≤ f ((p : ℝ) / (q : ℝ)) := (global_range_of_bddBelow_tail hf h0 hbdd _).1
  by_contra hnot
  have heq : f ((p : ℝ) / (q : ℝ)) = -1 := le_antisymm (not_lt.mp hnot) hlo
  have h1 := (eq_neg_one_forces_int_multiples hf h0 hbdd heq (p * p) (Nat.mul_pos hp hp)).1
  have h2 := (eq_neg_one_forces_int_multiples hf h0 hbdd heq (p * q) (Nat.mul_pos hp hq)).2
  have harg : ((p * p : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) =
      ((p * q : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) ^ 2 := by
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hq0]
  rw [harg] at h1
  linarith

end AlzerSalinas
