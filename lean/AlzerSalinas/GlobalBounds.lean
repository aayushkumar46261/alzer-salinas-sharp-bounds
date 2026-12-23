import AlzerSalinas.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Sharp Global Range `[-1, 2]` and Rational Exclusion on `ℚ_{>0}`

Main results improving W. Fechner (2022/2023), who established (under mild regularity
such as finite limits at `±4`) that solutions with `f 0 ≠ 0` satisfy `f x ≤ 2` on `ℝ`,
`-1 ≤ f x` on `(0, ∞)`, and `-6 ≤ f x` on `ℝ`.

Here we prove (with no continuity, differentiability, or limit assumptions):
1. `blowup_of_lt_neg_one`: if `0 < f 0` and `f x₀ < -1`, then
   `f (2^n * x₀) ≤ -1 - 3^n * (-1 - f x₀)` for all `n : ℕ`.
2. `global_range_of_bddBelow_tail`: if `0 < f 0` and `f` is bounded below on `[a, ∞)`
   for some arbitrary `a : ℝ`, then `-1 ≤ f x ≤ 2` for all `x : ℝ`.
3. `step_satisfiesAS_iff`: `f_a(x) = if x < 0 then a else 2` satisfies (AS) iff
   `-1 ≤ a ≤ 2`, showing both endpoints `-1` and `2` are simultaneously sharp.
4. `eq_neg_one_forces_int_multiples` & `gt_neg_one_at_pos_rat`: under tail boundedness
   below, `f x₀ = -1` forces `f (m * x₀) = -1` and `f (m * x₀^2) = 2` for all `m ≥ 1`,
   and consequently `-1 < f (p / q)` for all positive rationals `p / q` (`p, q ≥ 1`).
-/

namespace AlzerSalinas

private lemma nat_le_two_pow (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    linarith

private lemma nat_le_three_pow (m : ℕ) : (m : ℝ) ≤ (3 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
    have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
    linarith

/-- **Doubling-Orbit Blowup Lemma:** If `f` satisfies (AS) with `0 < f 0` and takes
a value `f x₀ < -1`, then `f (2^n * x₀) ≤ -1 - 3^n * (-1 - f x₀)` for all `n : ℕ`. -/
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

/-- Helper lemma: if `0 < f 0` and `f` is bounded below on `(0, ∞)`, then
`-1 ≤ f x ≤ 2` for all `x : ℝ`. (Strictly subsumed by `global_range_of_bddBelow_tail`.) -/
private lemma global_range_of_bddBelow_pos {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (hpos : ∀ t : ℝ, 0 < t → -1 ≤ f t) (x : ℝ) : -1 ≤ f x ∧ f x ≤ 2 := by
  refine ⟨?_, le_two_of_f_zero_pos hf h0 x⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · by_contra hlt
    push Not at hlt
    set ε : ℝ := -1 - f x
    have hε : 0 < ε := by linarith
    have hblow := blowup_of_lt_neg_one hf h0 x hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (max (-x) ((3 + ε) / ε))
    have h2gt : (n : ℝ) ≤ (2 : ℝ) ^ n := nat_le_two_pow n
    have h3gt : (n : ℝ) ≤ (3 : ℝ) ^ n := nat_le_three_pow n
    have hsum_pos : 0 < (2 : ℝ) ^ n + x := by
      have : -x < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      linarith
    have hf_sum : -1 ≤ f ((2 : ℝ) ^ n + x) := hpos _ hsum_pos
    have hf_2n : f ((2 : ℝ) ^ n) ≤ 2 := le_two_of_f_zero_pos hf h0 _
    have hstep := hf ((2 : ℝ) ^ n) x
    have hprod_ge : 2 * f x ≤ f ((2 : ℝ) ^ n) * f x :=
      mul_le_mul_of_nonpos_right hf_2n (by linarith)
    have hbn := hblow n
    have h3mul : 3 + ε < (n : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    nlinarith
  · linarith
  · exact hpos x hx

/-- **Theorem 1 (Eventual-Tail Sharp Global Range `[-1, 2]`):**
Let `f : ℝ → ℝ` satisfy (AS) with `0 < f 0`. If `f` is bounded below on `[a, ∞)` for
some arbitrary `a : ℝ` (no assumptions whatsoever on `(-∞, a)`), then
`-1 ≤ f x ≤ 2` for all `x : ℝ`. -/
theorem global_range_of_bddBelow_tail {f : ℝ → ℝ} (hf : SatisfiesAS f) (h0 : 0 < f 0)
    (hbdd : ∃ a L : ℝ, ∀ x : ℝ, a ≤ x → L ≤ f x) (x : ℝ) : -1 ≤ f x ∧ f x ≤ 2 := by
  obtain ⟨a, L, hL⟩ := hbdd
  have hpos : ∀ t : ℝ, 0 < t → -1 ≤ f t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    set ε : ℝ := -1 - f t
    have hε : 0 < ε := by linarith
    have hblow := blowup_of_lt_neg_one hf h0 t hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (max (a / t) ((-1 - L) / ε))
    have h2gt : (n : ℝ) ≤ (2 : ℝ) ^ n := nat_le_two_pow n
    have h3gt : (n : ℝ) ≤ (3 : ℝ) ^ n := nat_le_three_pow n
    have hge_a : a ≤ (2 : ℝ) ^ n * t := by
      have hat : a < (n : ℝ) * t :=
        (div_lt_iff₀ ht).mp (lt_of_le_of_lt (le_max_left _ _) hn)
      have hnt : (n : ℝ) * t ≤ (2 : ℝ) ^ n * t := mul_le_mul_of_nonneg_right h2gt ht.le
      linarith
    have hLn : L ≤ f ((2 : ℝ) ^ n * t) := hL _ hge_a
    have hbn := hblow n
    have hmul : -1 - L < (n : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    nlinarith
  exact global_range_of_bddBelow_pos hf h0 hpos x

/-- **Theorem 2 (Sharpness — Extremal Step Family):**
For any `a : ℝ`, the step function `f_a(x) = if x < 0 then a else 2` satisfies (AS)
for all `x y : ℝ` if and only if `-1 ≤ a ≤ 2`. In particular, `f_{-1}` simultaneously
attains both sharp bounds `-1` and `2`. -/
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

/-- **Theorem 3a (Rigid Attainment of `-1`):** Under tail boundedness below and `0 < f 0`,
if `f x₀ = -1` for some `x₀ : ℝ`, then `f (m * x₀) = -1` and `f (m * x₀^2) = 2` for
every integer `m ≥ 1`. -/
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
      have hsum_eq : (k : ℝ) * x₀ + x₀ = ((k + 1 : ℕ) : ℝ) * x₀ := by push_cast; ring
      have hmul_eq : ((k : ℝ) * x₀) * x₀ = (k : ℝ) * x₀ ^ 2 := by ring
      rw [ih1, hx₀, hsum_eq, hmul_eq] at hstep
      have hnext1 : f (((k + 1 : ℕ) : ℝ) * x₀) = -1 := by
        have hlo' : -1 ≤ f (((k + 1 : ℕ) : ℝ) * x₀) := (hr _).1
        have hhi' : f ((k : ℝ) * x₀ ^ 2) ≤ 2 := (hr _).2
        nlinarith
      have hstep2 := hf (((k + 1 : ℕ) : ℝ) * x₀) x₀
      have hmul2 : (((k + 1 : ℕ) : ℝ) * x₀) * x₀ = ((k + 1 : ℕ) : ℝ) * x₀ ^ 2 := by ring
      rw [hnext1, hx₀, hmul2] at hstep2
      have hnext2 : f (((k + 1 : ℕ) : ℝ) * x₀ ^ 2) = 2 := by
        have hlo2 : -1 ≤ f (((k + 1 : ℕ) : ℝ) * x₀ + x₀) := (hr _).1
        have hhi2 : f (((k + 1 : ℕ) : ℝ) * x₀ ^ 2) ≤ 2 := (hr _).2
        nlinarith
      exact ⟨hnext1, hnext2⟩

/-- **Theorem 3b (Rational Exclusion of `-1` on `ℚ_{>0}`):** Under tail boundedness
below and `0 < f 0`, `-1 < f (p / q)` for all integers `p, q ≥ 1`. -/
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
