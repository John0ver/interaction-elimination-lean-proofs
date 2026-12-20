module

public import PaperMath.Common.StageObservationCap

/-! An explicit product bound for actual observations on a path. -/
@[expose] public section
namespace PaperMath.C2
noncomputable section
variable {R : ℕ} {L : ℝ}

theorem log_large (hR : 16 ≤ R) : 1 ≤ Real.log (R:ℝ) := by
  have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
    (by linarith : (2:ℝ)^2 ≤ R)
  rw [Real.log_pow,Nat.cast_ofNat] at h
  linarith [Real.log_two_gt_d9]

theorem rate_product (hR : 16 ≤ R) (hL : Real.log ((R:ℝ)+1) ≤ L) :
    (R:ℝ) * observationRate R L ≤
      2^35 * R * L * Real.log ((R:ℝ)*L) * Real.log (R:ℝ) := by
  have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
  have hp : 0 < (R:ℝ) := by linarith
  have hx := log_large hR
  have hl := hx.trans ((Real.log_le_log hp (by linarith : (R:ℝ) ≤ (R:ℝ)+1)).trans hL)
  have hh := le_mul_of_one_le_right hp.le hl
  have ht := hx.trans (Real.log_le_log hp hh)
  have hy : 0 < (R:ℝ)*L := hp.trans_le hh
  have he := Real.log_le_log (by linarith : 0 < 2 + 7 * R * L)
    (by nlinarith only [hr,hh] : 2 + 7 * R * L ≤ ((R:ℝ)*L)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at he
  have h0 : 0 ≤ L := by linarith
  have he' := mul_le_mul_of_nonneg_left he
    (mul_nonneg h0 (zero_le_one.trans hx))
  have hs := le_mul_of_one_le_right (mul_nonneg h0 (zero_le_one.trans hx)) ht
  have hb := le_mul_of_one_le_right h0 hx
  rw [show (2:ℝ)^35 * R * L * Real.log ((R:ℝ)*L) * Real.log (R:ℝ) =
      R * ((2:ℝ)^35 * L * Real.log ((R:ℝ)*L) * Real.log (R:ℝ)) by ring]
  apply mul_le_mul_of_nonneg_left _ hp.le
  unfold observationRate verificationRate
  linarith only [he',hs,hb,h0]

end
end PaperMath.C2
