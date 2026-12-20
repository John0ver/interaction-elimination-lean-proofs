module

public import PaperMath.Common.LowRadius
public import PaperMath.Common.CorrectionCost
public import PaperMath.Appendix.JIsolation

/-! J.15–J.16. All terms are kept separately, including the expected
fallback charge. The only price relation needed in these upper bounds is wL ≤ 2γ. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open JIsolation
variable {R t q v h : ℕ} {w γ L : ℝ}

theorem acq_floor (R : ℕ) (hL : 2 ≤ L) :
    0 ≤ acquisition R L ∧ (R:ℝ)/L ≤ acquisition R L := by
  have hL0 : 0 < L := by linarith
  have h : (R:ℝ)/L ≤ acquisition R L := by
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (log_succ_one hL).le) hL0.le
  exact ⟨le_trans (by positivity) h,h⟩

theorem appendix_J15 (hr : 16 ≤ R) (ht : 1 ≤ t) (hL : 2 ≤ L)
    (hq : 1 ≤ q) (hv : 1 ≤ v) (hq' : (q:ℝ) ≤ 2*L)
    (hv' : (v:ℝ) ≤ 4*Real.log (L+1)) (ht' : (R:ℝ)/(32*q*v) ≤ t) :
    (R:ℝ)/t ≤ 32*q*v ∧ (R:ℝ)/t ≤ 256*L*Real.log (L+1) ∧
      Real.log ((R:ℝ)/t) ≤ 8*Real.log (L+1) := by
  have hL0 : 0 < L := by linarith
  have hr0 : (0:ℝ)<R := Nat.cast_pos.mpr (by omega)
  have ht0 : (0:ℝ)<t := Nat.cast_pos.mpr ht
  have hq0 : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hv0 : (0:ℝ)<v := Nat.cast_pos.mpr hv
  have hx : (R:ℝ)/t ≤ 32*q*v := (div_le_iff₀ ht0).mpr (by
    linarith only [(div_le_iff₀ (by positivity : (0:ℝ) < 32*q*v)).mp ht'])
  have hy : (R:ℝ)/t ≤ 256*L*Real.log (L+1) := hx.trans (by
    linarith only [mul_le_mul hq' hv' hv0.le (by positivity)])
  refine ⟨hx,hy,(Real.log_le_log (by positivity) hy).trans ?_⟩
  have ha := log_succ_one hL
  have h := zero_lt_one.trans ha
  have hl : Real.log 256 ≤ 6 := by
    rw [show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) h.ne',Real.log_mul (by norm_num) hL0.ne']
  linarith [Real.log_le_sub_one_of_pos h,Real.log_le_log hL0 (by linarith : L ≤ L+1)]

theorem price_mul (hw : 0 ≤ w) (hp : w*L ≤ 2*γ) (hL : 2 ≤ L)
    {X d : ℝ} (hd : 0 ≤ d) (h : X ≤ d * ((R:ℝ)*Real.log (L+1))) :
    w * X ≤ 2*d * (γ*acquisition R L) := by
  have hl : 0 < L := by linarith
  have ha := (acq_floor R hL).1
  calc
    _ ≤ w * (d * (R*Real.log (L+1))) := mul_le_mul_of_nonneg_left h hw
    _ = w*L * (d*acquisition R L) := by unfold acquisition; field_simp
    _ ≤ 2*γ * (d*acquisition R L) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

theorem certificate_price (ht : 1 ≤ t) (hp : w*L ≤ 2*γ)
    (hg : 0 ≤ γ) :
    w * (R * L / ((2*t+1:ℕ):ℝ)) ≤ 2*γ * ((R:ℝ)/t) := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hc : (t:ℝ) ≤ ((2*t+1:ℕ):ℝ) := by exact_mod_cast (show t ≤ 2*t+1 by omega)
  rw [show w * (R * L / ((2*t+1:ℕ):ℝ)) = w * L * ((R:ℝ) / ((2*t+1:ℕ):ℝ)) by ring]
  exact mul_le_mul hp (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht' hc)
    (by positivity) (by positivity)

theorem appendix_J16 (hr : 16 ≤ R) (ht : 1 ≤ t) (hL : 2 ≤ L)
    (hq : L ≤ q) (hrq : q^2 ≤ 4*R)
    (hh : (h:ℝ) ≤ R/(2*q:ℝ)) (hw : 0 ≤ w) (hg : 0 ≤ γ) (hp : w*L ≤ 2*γ)
    (ht' : (R:ℝ)/t ≤ 256*L*Real.log (L+1))
    (hl : Real.log ((R:ℝ)/t) ≤ 8*Real.log (L+1)) :
    γ*h ≤ γ * (R/(2*L)) ∧
    w*(R * Real.log ((R:ℝ)/t)) ≤ 16*(γ*acquisition R L) ∧
    w*(R * L / ((2*t+1:ℕ):ℝ)) ≤ 512*(γ*L*Real.log (L+1)) ∧
    512*(γ*L*Real.log (L+1)) ≤ 2048*(γ*acquisition R L) ∧
    w*((L+Real.log R)/(R:ℝ)^2) ≤ 4*γ/(L*R) ∧ 4*γ/(L*R) ≤ 4*(γ*acquisition R L) := by
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  have hr0 : (0:ℝ) < R := by linarith
  have hL0 : 0 < L := by linarith
  have hs : L^2 ≤ 4*R := (pow_le_pow_left₀ hL0.le hq 2).trans (by exact_mod_cast hrq)
  have ha := zero_lt_one.trans (log_succ_one hL)
  refine ⟨mul_le_mul_of_nonneg_left (hh.trans
    (div_le_div_of_nonneg_left hr0.le (by positivity) (by linarith))) hg,?_,?_,?_,?_,?_⟩
  · have h := price_mul hw hp hL (R := R) (by norm_num : (0:ℝ) ≤ 8)
      (show R * Real.log ((R:ℝ)/t) ≤ 8 * (R * Real.log (L+1)) by
        linarith only [mul_le_mul_of_nonneg_left hl hr0.le])
    linarith only [h]
  · apply (certificate_price ht hp hg).trans
    linarith only [mul_le_mul_of_nonneg_left ht' hg]
  · rw [acquisition,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hL0]
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hg ha.le)]
  · have hLR : L ≤ R := by nlinarith
    have h1 : L + Real.log R ≤ 2*R := by linarith [Real.log_le_sub_one_of_pos hr0]
    apply (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h1 (sq_nonneg (R:ℝ))) hw).trans
    field_simp
    linarith
  · have h1 : 1/(L*R) ≤ (R:ℝ)/L := by
      rw [div_le_div_iff₀ (by positivity) hL0]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (R:ℝ)^2 by nlinarith) hL0.le]
    rw [div_eq_mul_one_div]
    linarith only [mul_le_mul_of_nonneg_left (h1.trans (acq_floor R hL).2) hg]

end
end PaperMath.Correction
