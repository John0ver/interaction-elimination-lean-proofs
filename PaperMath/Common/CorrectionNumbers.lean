module

public import PaperMath.Common.OddMajority
public import PaperMath.Common.ConfidenceScale

/-! Exact J.5, J.6 and fallback sample counts. The verification
height is independent of the number of attempts. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open BoundedBlock
variable {R t : ℕ} {δ : ℝ}

def sample (R t : ℕ) := repetitions (4*R/(t:ℝ))
def fallback (R : ℕ) (δ : ℝ) := repetitions (8*R/δ)
def height (δ : ℝ) := ⌈Real.logb 2 (8/δ)⌉₊ + 1
def retries (R : ℕ) := ⌈Real.logb 3 ((R:ℝ)^3)⌉₊

theorem appendix_J5 (ht : 1 ≤ t) (hu : 2*t ≤ R) :
    0 < sample R t ∧ Odd (sample R t) ∧
    (R:ℝ) * Real.exp (-(sample R t:ℝ)/32) ≤ (t:ℝ)/4 ∧
    (sample R t:ℝ) ≤ 300 * Real.log (R / (t:ℝ)) := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have h : (2:ℝ) ≤ R/(t:ℝ) := (le_div_iff₀ ht').mpr (by exact_mod_cast hu)
  have ha : (2:ℝ) ≤ 4*R/(t:ℝ) := by rw [mul_div_assoc]; linarith
  have hb := repetitions_le ha
  have he := repetitions_error (one_le_two.trans ha)
  refine ⟨repetitions_pos _,repetitions_odd _,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left he hr.le).trans_eq
    field_simp
  · have hl := Real.log_le_log (by norm_num) h
    rw [mul_div_assoc,Real.log_mul (by norm_num) (by positivity),
      show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at hb
    rw [sample,mul_div_assoc]
    linarith

theorem confidence (hd : 0 < δ) (he : δ ≤ 1/8) :
    2 ≤ Real.log 8 ∧ Real.log 8 ≤ Real.log (1/δ) ∧ Real.log 2 ≤ 1 := by
  refine ⟨?_,Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith)),
    by linarith [Real.log_two_lt_d9]⟩
  rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  push_cast
  linarith [two_thirds_lt_log_two]

theorem appendix_J6 (hd : 0 < δ) (he : δ ≤ 1/8) :
    1 ≤ height δ ∧ (height δ:ℝ) ≤ 4 * Real.log (1/δ) ∧
    Real.exp (-(height δ:ℝ)) ≤ δ/16 := by
  obtain ⟨ha,hb,hc⟩ := confidence hd he
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h8 : Real.log (8/δ) = Real.log 8 + Real.log (1/δ) := by
    rw [Real.log_div (by norm_num) hd.ne',one_div,Real.log_inv,sub_eq_add_neg]
  have ht : 0 ≤ Real.logb 2 (8/δ) := div_nonneg (by linarith) h2.le
  have hq := Nat.le_ceil (Real.logb 2 (8/δ))
  have hq' := Nat.ceil_lt_add_one ht
  have hv : Real.logb 2 (8/δ) ≤ 3 * Real.log (1/δ) := by
    rw [Real.logb,div_le_iff₀ h2]
    linarith only [h8,hb,mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
      (by linarith : 0 ≤ Real.log (1/δ))]
  have hh : Real.log (8/δ) ≤ Real.logb 2 (8/δ) :=
    (le_div_iff₀ h2).mpr (mul_le_of_le_one_right (by linarith) hc)
  have h16 : Real.log (16/δ) = Real.log 2 + Real.log (8/δ) := by
    rw [show (16:ℝ)/δ = 2*(8/δ) by ring,Real.log_mul (by norm_num) (by positivity)]
  refine ⟨by unfold height; omega,?_,?_⟩
  · unfold height; push_cast; linarith
  · have hL : Real.log (16/δ) ≤ (height δ:ℝ) := by
      unfold height; push_cast; linarith
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num),one_mul,mul_comm δ]
    exact (div_le_iff₀ hd).mp ((Real.log_le_iff_le_exp (by positivity)).mp hL)

theorem fallback_bound (hR : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) :
    0 < fallback R δ ∧ Odd (fallback R δ) ∧
    R * Real.exp (-(fallback R δ:ℝ)/32) ≤ δ/8 ∧
    (fallback R δ:ℝ) ≤ 200 * (Real.log (1/δ) + Real.log R) := by
  have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
  have hp : 0 < (R:ℝ) := by linarith
  have ha : (2:ℝ) ≤ 8*R/δ := (le_div_iff₀ hd).mpr (by linarith)
  refine ⟨repetitions_pos _,repetitions_odd _,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left (repetitions_error (one_le_two.trans ha)) hp.le).trans_eq
    field_simp
  · have h := repetitions_le ha
    have hl : Real.log (8*R/δ) = Real.log 8 + Real.log R + Real.log (1/δ) := by
      rw [Real.log_div (by positivity) hd.ne',Real.log_mul (by norm_num) hp.ne',
        one_div,Real.log_inv,sub_eq_add_neg]
    unfold fallback
    linarith only [h,hl,(confidence hd he).2.1,(Acquisition.logs hR).1]

end
end PaperMath.Correction
