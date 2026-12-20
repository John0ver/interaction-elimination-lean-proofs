module

public import PaperMath.Common.LeafExponent
public import PaperMath.Common.AcquisitionRatio

/-! H.25–H.26. The padded advice estimate actually saves one bit.
Both the intermediate logarithm and the stated positive-part bound
are retained here. -/
@[expose] public section
namespace PaperMath.Advice
noncomputable section
variable {R c n t : ℝ} {b : ℕ}

def denominator (c : ℝ) := (16*c+2)*Real.log 2 + Real.log (4/3)
def target (R c : ℝ) := R / Real.log 7 * max (Real.log (R / (32*(c+1)))) 0

theorem appendix_H25 (h : 3/4 ≤ (2:ℝ)^b * envelope R t) :
    3/4 ≤ (2:ℝ)^(b+1) * envelope R t ∧
    residual R t ≤ (b+1:ℝ)*Real.log 2 + Real.log (4/3) := by
  have hh : 3/4 ≤ (2:ℝ)^(b+1) * envelope R t := h.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
      (Real.exp_pos _).le)
  have hl := Real.log_le_log (by norm_num) hh
  rw [show (3:ℝ)/4 = (4/3:ℝ)⁻¹ by norm_num,Real.log_inv,
    envelope,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at hl
  push_cast at hl
  exact ⟨hh,by linarith⟩

theorem denom_bounds (hc : 0 ≤ c) :
    0 < denominator c ∧ 2*denominator c ≤ 32*(c+1) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h4 := Real.log_pos (by norm_num : (1:ℝ)<4/3)
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
  unfold denominator
  exact ⟨by positivity,by nlinarith [Real.log_two_lt_d9]⟩

theorem recover_time (hr : 0 < R) (ht : 0 ≤ t) {D : ℝ} (hd : 0 < D)
    (h : residual R t ≤ D) :
    R / Real.log 7 * max (Real.log (R/(2*D))) 0 ≤ t := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have e : 0 < Real.exp (Real.log 7 * (t/R)) := Real.exp_pos _
  rw [residual,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ e] at h
  have hh : R/(2*D) ≤ Real.exp (Real.log 7 * (t/R)) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [h])
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_exp] at hl
  apply le_trans (mul_le_mul_of_nonneg_left (max_le hl (by positivity))
    (by positivity : 0 ≤ R / Real.log 7))
  exact le_of_eq (by field_simp)

theorem appendix_H26 (hr : 0 < R) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hb : (b:ℝ) ≤ 16*c+1) (hn : t ≤ 16*n+1)
    (h : 3/4 ≤ (2:ℝ)^b * envelope R t) :
    target R c ≤ R / Real.log 7 * max (Real.log (R/(2*denominator c))) 0 ∧
    R / Real.log 7 * max (Real.log (R/(2*denominator c))) 0 ≤ 16*n+1 := by
  obtain ⟨hd,hb'⟩ := denom_bounds hc
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  refine ⟨mul_le_mul_of_nonneg_left (max_le_max
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hr.le (by positivity) hb'))
    le_rfl) (by positivity),?_⟩
  apply le_trans (recover_time hr ht hd _) hn
  apply (appendix_H25 h).2.trans
  unfold denominator
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) h2.le) _

theorem tradeoff (hr : 0 < R) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hb : (b:ℝ) ≤ 16*c+1) (hn : t ≤ 16*n+1)
    (h : 3/4 ≤ (2:ℝ)^b * envelope R t) :
    target R c ≤ 16*n+1 :=
  (appendix_H26 hr hc ht hb hn h).1.trans (appendix_H26 hr hc ht hb hn h).2

end
end PaperMath.Advice
