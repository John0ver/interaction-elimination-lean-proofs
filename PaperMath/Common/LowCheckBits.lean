module

public import PaperMath.Common.LowRadius
public import PaperMath.Common.CheckVolume

/-! J.13–J.14. The comparison of the volume bound is carried out
at the unrounded radius, with the ceiling error retained. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
variable {R q v t : ℕ}

theorem entropy_mono {r x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hr : y ≤ r) :
    x * Real.logb 2 (Real.exp 1 * r / x) ≤ y * Real.logb 2 (Real.exp 1 * r / y) := by
  have hy' := hx.trans_le hy
  have hr' := hy'.trans_le hr
  have he : Real.log (Real.exp 1 * r / x) =
      Real.log (Real.exp 1 * r / y) + Real.log (y/x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hl : 1 ≤ Real.log (Real.exp 1 * r / y) := by
    rw [mul_div_assoc,Real.log_mul (by positivity) (by positivity),Real.log_exp]
    exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hy').mpr hr))
  have hz := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hy' hx)) hx.le
  rw [sub_mul,div_mul_cancel₀ _ hx.ne'] at hz
  rw [Real.logb,Real.logb,← mul_div_assoc,← mul_div_assoc,he]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  nlinarith

theorem appendix_J13 (ht : 1 ≤ t) (hu : 2*t ≤ R) (hq : 1024 ≤ q) (hv : 11 ≤ v)
    (hr : (t:ℝ) ≤ (R:ℝ)/(16*q*v)) :
    (checkBits R (2*t):ℝ) ≤ (R:ℝ)/(8*q*v) * Real.logb 2 (8*Real.exp 1*q*v) + 2 := by
  have hq' : (1024:ℝ) ≤ q := by exact_mod_cast hq
  have hv' : (11:ℝ) ≤ v := by exact_mod_cast hv
  have hq0 : (0:ℝ) < q := by linarith
  have hv0 : (0:ℝ) < v := by linarith
  have hr0 : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hh : ((2*t:ℕ):ℝ) ≤ R/(8*q*v:ℝ) := by
    rw [show (R:ℝ)/(8*q*v) = 2*((R:ℝ)/(16*q*v)) by ring]
    push_cast
    linarith
  have h := entropy_mono (by positivity : (0:ℝ) < ((2*t:ℕ):ℝ)) hh
    (div_le_self hr0.le (by nlinarith))
  rw [show Real.exp 1 * R / ((R:ℝ)/(8*q*v)) = 8 * Real.exp 1 * q * v by field_simp] at h
  exact (bits_bound (by omega) hu).trans (add_le_add h le_rfl)

theorem low_log (hq : 1024 ≤ q) :
    Real.logb 2 (8*Real.exp 1*q*width q) ≤ 3*width q := by
  let v := width q
  have hv : 11 ≤ v := (wide hq).1
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr (by omega)
  have ha : Real.logb 2 (8*Real.exp 1) ≤ ((5:ℕ):ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
    linarith [Real.exp_one_lt_d9]
  have hb : Real.logb 2 q ≤ v := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hq',Real.rpow_natCast]
    exact_mod_cast (Nat.le_succ _).trans (width_spec q).1
  have hc : Real.logb 2 v ≤ ((v-1:ℕ):ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hv',Real.rpow_natCast]
    have h : v-1 < 2^(v-1) := Nat.lt_two_pow_self
    exact_mod_cast (show v ≤ 2^(v-1) by omega)
  change Real.logb 2 (8*Real.exp 1*q*v) ≤ 3*v
  rw [Real.logb_mul (by positivity) hv'.ne',Real.logb_mul (by positivity) hq'.ne']
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hc
  push_cast at ha
  linarith [show (11:ℝ) ≤ v by exact_mod_cast hv]

theorem appendix_J14 (hq : 1024 ≤ q) (hR : q^2 ≤ 4*R) :
    (checkBits R (2*lowRadius R q (width q)):ℝ) ≤ (R:ℝ)/(2*q) := by
  obtain ⟨hv,hv'⟩ := wide hq
  obtain ⟨ht,_,hr,hu⟩ := appendix_J11 hq hv hv' hR
  have hq' : (1024:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have hv0 : (0:ℝ)<width q := Nat.cast_pos.mpr (by omega)
  have hR' : (q:ℝ)^2 ≤ 4*R := by exact_mod_cast hR
  have h2 : (2:ℝ) ≤ R/(8*(q:ℝ)) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  apply (appendix_J13 ht hu.le hq hv hr).trans
  have h := mul_le_mul_of_nonneg_left (low_log hq)
    (by positivity : 0 ≤ (R:ℝ)/(8*q*width q))
  apply (add_le_add h h2).trans_eq
  field_simp
  ring

end
end PaperMath.Correction
