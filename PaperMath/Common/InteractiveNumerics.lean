module

public import PaperMath.Common.InteractiveParameters

/-! Scalar estimates in B.30, B.32 and B.33. -/
@[expose] public section
namespace PaperMath.Interactive
noncomputable section
variable {Φ L K w γ h g B k : ℝ} {M : ℕ}

theorem positive_height (hL : 0 < L) (hh : L / (2 * Real.log 7) ≤ h) : 0 < h :=
  lt_of_lt_of_le (div_pos hL (mul_pos (by norm_num) (Real.log_pos (by norm_num)))) hh

theorem retained_scaled (hw : 0 < w) (hg : 0 < γ) (hK : 0 ≤ K)
    (hp : γ/2 ≤ w * L) (hm : 1/2 < g) (ht : 0 < h)
    (hh : L / (2 * Real.log 7) ≤ h) (hb : B ≤ K / (g*w)) :
    B / h ≤ 8 * Real.log 7 * (K/γ) := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hgp : 0 < g := by linarith
  rw [div_le_iff₀ (by positivity)] at hh
  have h1 : γ ≤ 4 * Real.log 7 * w * h := by
    linarith only [hp,mul_le_mul_of_nonneg_left hh hw.le]
  have h2 : γ ≤ 8 * Real.log 7 * (g*w) * h := by
    linarith only [h1,mul_le_mul_of_nonneg_right hm.le
      (by positivity : 0 ≤ 8 * Real.log 7 * w * h)]
  apply (div_le_div_of_nonneg_right hb ht.le).trans
  rw [div_le_iff₀ ht,div_le_iff₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀ hg]
  linarith only [mul_le_mul_of_nonneg_right h2 hK]

theorem inverse_mass_log (hm : 1/2 < g) : Real.logb 2 (1/g) ≤ 1 := by
  have hp : 0 < g := by linarith
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num)),one_mul]
  exact Real.log_le_log (by positivity) ((div_le_iff₀ hp).mpr (by linarith))

theorem logb_count_bound (hΦ : 1024 < Φ) (hM : Real.log M < Φ/50) :
    Real.logb 2 M < 3 * Φ/100 := by
  have h2 : 2/3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb,div_lt_iff₀ (by linarith : 0 < Real.log 2)]
  linarith only [hM,mul_lt_mul_of_pos_left h2 (show 0 < Φ by linarith)]

theorem appendix_B33 (hΦ : 1024 < Φ) (hk : 1/16 < k) (hlo : k < Φ/16384)
    (hM : Real.log M < Φ/50) (hm : 1/2 < g) (hc : B/h ≤ 8 * Real.log 7 * k)
    (hbound : Φ ≤ 4 * (Real.logb 2 M + Real.logb 2 (1/g) + B/h)) : False := by
  have hk0 : 0 < k := by linarith
  have hu : Φ < 3/25 * Φ + 4 + 64*k := by
    linarith only [hbound,logb_count_bound hΦ hM,inverse_mass_log hm,hc,
      mul_lt_mul_of_pos_right BSC.log_seven_lt_two hk0]
  have hv : 3/25 * Φ + 4 + 64*k < (3/25 + 1/256 + 1/256) * Φ := by linarith
  linarith

end
end PaperMath.Interactive
