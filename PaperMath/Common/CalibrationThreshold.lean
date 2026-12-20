module

public import PaperMath.Common.CalibrationPrices

/-! Explicit inequalities for the geometric branch with calibration. -/
@[expose] public section
namespace PaperMath.Calibration
noncomputable section
variable {r m : ℕ}

theorem root_one (hr : 1 ≤ r) : 1 ≤ Real.sqrt r :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hr)

theorem H_lower (hr : 1 ≤ r) : Real.log 2 ≤ H r := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact (Real.log_le_log (by norm_num : (0:ℝ)<2)
    (by linarith : (2:ℝ) ≤ (r:ℝ)+1)).trans
      (le_mul_of_one_le_left (Real.log_nonneg (by simp)) (root_one hr))

theorem H_large (hr : 16 ≤ r) : 2 ≤ H r := by
  have hh : (16:ℝ) ≤ r := by exact_mod_cast hr
  have h4 : 4 ≤ Real.sqrt (r:ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (by linarith : (2:ℝ) ≤ (r:ℝ)+1)
  have ht := mul_le_mul h4 hl (Real.log_pos (by norm_num)).le (Real.sqrt_nonneg _)
  unfold H
  linarith only [ht,two_thirds_lt_log_two]

theorem u_bounds (hr : 1 ≤ r) :
    1 ≤ residualScale r ∧ residualScale r ≤ H r / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := one_le_logb_two_succ hr
  have he : Real.sqrt (Real.logb 2 ((r:ℝ)+1)) ≤ Real.logb 2 ((r:ℝ)+1) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hs)
  rw [residualScale,Real.sqrt_mul (Nat.cast_nonneg _),H,mul_div_assoc]
  exact ⟨one_le_mul_of_one_le_of_one_le (root_one hr) (Real.one_le_sqrt.mpr hs),
    mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)⟩

theorem U_bound (m : ℕ) (hr : 1 ≤ r) :
    1 + 4 * (m:ℝ) * residualScale r ≤ 8 / Real.log 2 * Λ m r ∧
    8 / Real.log 2 * Λ m r ≤ L m r := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv := (div_le_iff₀ h2).mp (show (8:ℝ)/Real.log 2 ≤ 32 from
    (div_le_iff₀ h2).mpr (by linarith [two_thirds_lt_log_two]))
  have hn : 0 ≤ Λ m r := BCH.scale_nonneg _ _
  have ha := (le_div_iff₀ h2).mp (u_bounds hr).2
  have hh := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)
  constructor
  · rw [expand,div_mul_eq_mul_div,le_div_iff₀ h2]
    have h := H_lower hr
    linarith only [h,hh,h2,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (h2.le.trans h)]
  · exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mpr hv) hn).trans (price_bounds _ hr).1

theorem appendix_F47 (hm : 1 ≤ m) (hr : 1 ≤ r) {φ : ℝ}
    (hl : (m:ℝ) * Real.sqrt r / 4 ≤ φ) :
    P m r / (16 * φ) ≤
      (Real.log 2 + (m:ℝ)*r*Real.log ((r:ℝ)+1)) / (4 * m * Real.sqrt r) ∧
    (Real.log 2 + (m:ℝ)*r*Real.log ((r:ℝ)+1)) / (4 * m * Real.sqrt r) ≤
      Real.log 2 / (4 * Real.sqrt r) + H r / 4 ∧
    Real.log 2 / (4 * Real.sqrt r) + H r / 4 ≤ Λ m r := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn := Real.log_nonneg (by simp : (1:ℝ) ≤ (r:ℝ)+1)
  have ht : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hh := root_one hr
  have hr0 : 0 < Real.sqrt r := by linarith
  refine ⟨?_,?_,?_⟩
  · unfold P BCH.acq
    rw [← mul_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · rw [add_div]
    apply add_le_add (div_le_div_of_nonneg_left h2.le (by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_right ht hr0.le])) _
    apply le_of_eq
    rw [H,div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination -4 * (m:ℝ) * Real.log ((r:ℝ)+1) *
      Real.sq_sqrt (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
  · have hx := div_le_div_of_nonneg_left h2.le (by norm_num : (0:ℝ)<4)
      (show (4:ℝ) ≤ 4 * Real.sqrt r by linarith)
    have ha := H_lower hr
    rw [expand]
    linarith only [hx,ha,h2,mul_nonneg hm0.le (h2.le.trans ha)]

end
end PaperMath.Calibration
