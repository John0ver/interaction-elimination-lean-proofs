module

public import PaperMath.Common.AcquisitionRatio

/-! Geometry of the one-block confidence scale in H.3 and H.4. -/
@[expose] public section
namespace PaperMath.Acquisition
noncomputable section
open Filter Topology
variable {R : ℕ}

def T (R : ℕ) := (R:ℝ) * Real.log ((R:ℝ)+1) / F R

theorem F_pos (hr : 1 ≤ R) : 0 < F R := zero_lt_one.trans_le (geometry hr).1

theorem F_le_card (R : ℕ) : F R ≤ R := by
  simpa [F] using (geometricF_le_geometricG (⊤ : Submodule (ZMod 2)
    (Fin R → ZMod 2))).trans (geometricG_le_card _)

theorem logs (hr : 16 ≤ R) : 8/3 ≤ Real.log R ∧ Real.log R ≤ Real.log ((R:ℝ)+1) ∧
    Real.log ((R:ℝ)+1) ≤ 2*Real.log R := by
  have h : (16:ℝ) ≤ R := by exact_mod_cast hr
  have h1 := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (by linarith : (2:ℝ)^4 ≤ R)
  have h2 := Real.log_le_log (by positivity : (0:ℝ)<R+1)
    (by nlinarith : (R:ℝ)+1 ≤ (R:ℝ)^2)
  rw [Real.log_pow] at h1 h2
  push_cast at h1 h2
  exact ⟨by linarith [two_thirds_lt_log_two],Real.log_le_log (by linarith) (by linarith),h2⟩

theorem square (hr : 1 ≤ R) : (F R)^2 < 24*R*Real.log ((R:ℝ)+1) := by
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have hl : 0 < Real.log ((R:ℝ)+1) := Real.log_pos (by linarith)
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hs := pow_le_pow_left₀ (F_pos hr).le (geometry hr).2.2 2
  rw [mul_pow,residualScale,Real.logb,Real.sq_sqrt (by positivity)] at hs
  apply hs.trans_lt
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ h2]
  linarith only [mul_lt_mul_of_pos_left two_thirds_lt_log_two (mul_pos hR hl)]

theorem scale (hr : 16 ≤ R) :
    Real.log ((R:ℝ)+1) ≤ T R ∧ F R < 24*T R ∧ F R + 8 < 27*T R := by
  have hf := F_pos (show 1 ≤ R by omega)
  obtain ⟨hl,hl',_⟩ := logs hr
  have h1 : Real.log ((R:ℝ)+1) ≤ T R := by
    rw [T,le_div_iff₀ hf,mul_comm]
    exact mul_le_mul_of_nonneg_right (F_le_card _) (by linarith)
  have h2 : F R < 24*T R := by
    rw [T,← mul_div_assoc,lt_div_iff₀ hf]
    linarith only [square (show 1 ≤ R by omega)]
  exact ⟨h1,h2,by linarith⟩

theorem T_pos (hr : 16 ≤ R) : 0 < T R := by
  have h := (logs hr).1.trans ((logs hr).2.1.trans (scale hr).1)
  linarith

theorem sqrt_scale (hr : 16 ≤ R) :
    Real.sqrt ((R:ℝ) * Real.log R) ≤ 5 * T R := by
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hp := T_pos hr
  have hf := F_pos (show 1 ≤ R by omega)
  have h : R * Real.log R ≤ T R * F R := by
    rw [T,div_mul_cancel₀ _ hf.ne']
    exact mul_le_mul_of_nonneg_left (logs hr).2.1 hR.le
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,h.trans (by nlinarith [mul_lt_mul_of_pos_left (scale hr).2.1 hp])⟩

end
end PaperMath.Acquisition
