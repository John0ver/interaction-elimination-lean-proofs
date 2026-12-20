module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

@[expose] public section

namespace PaperMath

/-- Pure parameter optimization for a family of bounds indexed by a natural
number. This is an auxiliary lemma, not an assumed geometric or coding bound. -/
theorem optimize_linear_reciprocal_bound {r m g : ℝ} (hr : 0 ≤ r) (hm : 0 < m)
    (hg : ∀ t : ℕ, g ≤ (t : ℝ) * m + r / (2 * (t : ℝ) + 1)) :
    g ≤ 2 * Real.sqrt (r * m) := by
  let v := Real.sqrt (r * m)
  let u := v / m
  let t := Nat.floor u
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hsquare : v ^ 2 = r * m := Real.sq_sqrt (mul_nonneg hr hm.le)
  have hu : 0 ≤ u := div_nonneg hv hm.le
  have hum : u * m = v := div_mul_cancel₀ _ hm.ne'
  have huv : u * v = r := by
    dsimp [u]
    rw [div_mul_eq_mul_div, div_eq_iff hm.ne']
    nlinarith [hsquare]
  have ht : (t : ℝ) ≤ u := Nat.floor_le hu
  have hut : u < (t : ℝ) + 1 := Nat.lt_floor_add_one u
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd : 0 < 2 * (t : ℝ) + 1 := by positivity
  have hud : u ≤ 2 * (t : ℝ) + 1 := by linarith
  have hfirst : (t : ℝ) * m ≤ v := by
    nlinarith [mul_le_mul_of_nonneg_right ht hm.le]
  have hsecond : r / (2 * (t : ℝ) + 1) ≤ v := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_left hud hv]
  have h := hg t
  change g ≤ 2 * v
  linarith

theorem one_le_logb_two_succ {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ Real.logb 2 ((r : ℝ) + 1) := by
  have harg : (2 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ r + 1)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) harg
  simpa using h

theorem ceil_logb_two_le_double {r : ℕ} (hr : 1 ≤ r) :
    (Nat.ceil (Real.logb 2 ((r : ℝ) + 1)) : ℝ) ≤
      2 * Real.logb 2 ((r : ℝ) + 1) := by
  have hl := one_le_logb_two_succ hr
  have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb 2 ((r : ℝ) + 1))
  linarith

theorem ceil_logb_two_pos {r : ℕ} (hr : 1 ≤ r) :
    (0 : ℝ) < Nat.ceil (Real.logb 2 ((r : ℝ) + 1)) := by
  have hl := one_le_logb_two_succ hr
  have hceil := Nat.le_ceil (Real.logb 2 ((r : ℝ) + 1))
  linarith

/-- Passing from a ceiling logarithm to the logarithm itself costs an explicit
factor bounded by 3/2 after the square root. -/
theorem two_sqrt_ceil_logb_le_three {r : ℕ} (hr : 1 ≤ r) :
    2 * Real.sqrt ((r : ℝ) * Nat.ceil (Real.logb 2 ((r : ℝ) + 1))) ≤
      3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) := by
  let l := Real.logb 2 ((r : ℝ) + 1)
  let m : ℝ := Nat.ceil l
  have hl : 0 ≤ l := le_trans (by norm_num) (one_le_logb_two_succ hr)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hml : m ≤ 2 * l := ceil_logb_two_le_double hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs1 := Real.sq_sqrt (mul_nonneg hr0 hm)
  have hs2 := Real.sq_sqrt (mul_nonneg hr0 hl)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  change (2 * Real.sqrt ((r : ℝ) * m)) ^ 2 ≤ (3 * Real.sqrt ((r : ℝ) * l)) ^ 2
  nlinarith [mul_le_mul_of_nonneg_left hml hr0, mul_nonneg hr0 hl]

/-- Auxiliary numerical optimization used after the genuine BCH finite-length
bound is proved. The hypothesis must be supplied by that theorem. -/
theorem optimize_binary_log_bound {r : ℕ} {g : ℝ} (hr : 1 ≤ r)
    (hg : ∀ t : ℕ, g ≤ (t : ℝ) * Nat.ceil (Real.logb 2 ((r : ℝ) + 1)) +
      (r : ℝ) / (2 * (t : ℝ) + 1)) :
    g ≤ 3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) :=
  (optimize_linear_reciprocal_bound (Nat.cast_nonneg r) (ceil_logb_two_pos hr) hg).trans
    (two_sqrt_ceil_logb_le_three hr)

end PaperMath
