module

public import PaperMath.Common.CompleteRaw
public import PaperMath.Appendix.J2

/-! J.25 and J.43. The dispatch predicate uses only the two prescribed
integer comparisons. It implies the real hypotheses on the large branch. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open Correction JIsolation
variable {R : ℕ} {δ L : ℝ}

def Low (R : ℕ) (δ : ℝ) := precision δ < 1024 ∨ precision δ ^ 2 ≤ 4*R

theorem sqrt_width (hr : 16 ≤ R) : 4 ≤ Real.sqrt R := by
  have h : (16:ℝ) ≤ R := by exact_mod_cast hr
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R),Real.sqrt_nonneg (R:ℝ)]

theorem log_sqrt (hr : 16 ≤ R) : Real.log ((R:ℝ)+1) ≤ Real.sqrt R := by
  have h := sqrt_width hr
  have hs := Real.sqrt_pos.mpr (by positivity : (0:ℝ)<R+1)
  have hl := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<Real.sqrt ((R:ℝ)+1)/4)
  rw [Real.log_div hs.ne' (by norm_num),Real.log_sqrt (by positivity),
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at hl
  have hh : Real.sqrt ((R:ℝ)+1) ≤ Real.sqrt R + 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R)]⟩
  linarith [Real.log_two_lt_d9]

theorem appendix_J25 (hr : 16 ≤ R) (hL : Real.sqrt R ≤ L) :
    raw R L ≤ 2 * acquisition R L := by
  have hl : 0 < L := by linarith [sqrt_width hr]
  have h : (R:ℝ)+1 ≤ (L+1)^2 := by
    nlinarith [Real.sqrt_nonneg (R:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R)]
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  rw [raw,acquisition,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) R)]

theorem appendix_J43 (hr : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) (hc : ¬ Low R δ) :
    Real.sqrt R ≤ (2*Real.sqrt R-1)*Real.log 2 ∧
    (2*Real.sqrt R-1)*Real.log 2 < (precision δ-1:ℝ)*Real.log 2 ∧
    (precision δ-1:ℝ)*Real.log 2 < Real.log (1/δ) := by
  have hq : (4:ℝ)*R < (precision δ:ℝ)^2 := by
    exact_mod_cast (show 4*R < precision δ ^ 2 from lt_of_not_ge (fun h => hc (Or.inr h)))
  have h := sqrt_width hr
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hL := Acquisition.log_eight hd he
  have hn : 0 ≤ Real.logb 2 (1/δ) := by rw [Real.logb]; exact div_nonneg (by linarith) h2.le
  have hm : 2*Real.sqrt R < precision δ := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (precision δ),Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R)]
  refine ⟨by nlinarith [two_thirds_lt_log_two],mul_lt_mul_of_pos_right (by linarith) h2,?_⟩
  rw [← lt_div_iff₀ h2,precision,← Real.logb]
  linarith [Nat.ceil_lt_add_one hn]

theorem high (hr : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) (hc : ¬ Low R δ) :
    Real.sqrt R < Real.log (1/δ) ∧ Real.log ((R:ℝ)+1) ≤ Real.log (1/δ) ∧
    raw R (Real.log (1/δ)) ≤ 2 * acquisition R (Real.log (1/δ)) := by
  obtain ⟨ha,hb,hc⟩ := appendix_J43 hr hd he hc
  have hl := ha.trans_lt (hb.trans hc)
  exact ⟨hl,(log_sqrt hr).trans hl.le,appendix_J25 hr hl.le⟩

end
end PaperMath.Complete
