module

public import PaperMath.Common.BoundedBlockNumerics
public import PaperMath.Common.ObservationLogBound

/-! Exact odd repetition count used for the bounded-block branch,
the calibration coordinate, and simulation of a local parity. -/
@[expose] public section
namespace PaperMath.BoundedBlock
noncomputable section
variable {a δ : ℝ} {R : ℕ}

def repetitions (a : ℝ) : ℕ := 32 * Nat.ceil (Real.logb 2 a) + 1

theorem repetitions_pos (a : ℝ) : 0 < repetitions a := by unfold repetitions; omega

theorem repetitions_odd (a : ℝ) : Odd (repetitions a) := by
  refine ⟨16 * Nat.ceil (Real.logb 2 a),?_⟩
  unfold repetitions
  omega

theorem repetitions_error (ha : 1 ≤ a) : Real.exp (-(repetitions a:ℝ)/32) ≤ 1/a := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hb : 0 ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) ha
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have he : Real.log a ≤ (Nat.ceil (Real.logb 2 a) : ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    calc
      _ = Real.logb 2 a * Real.log 2 := by
        rw [Real.logb,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
      _ ≤ _ := mul_le_of_le_one_right hb hl
  apply le_trans _ (show Real.exp (-Real.log a) ≤ 1/a by
    rw [Real.exp_neg,Real.exp_log hp,one_div])
  apply Real.exp_le_exp.mpr
  unfold repetitions
  push_cast
  linarith

theorem repetitions_le (ha : 2 ≤ a) : (repetitions a:ℝ) ≤ 100 * Real.log a := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) ha
  have h2 := two_thirds_lt_log_two
  have hf := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1 ≤ a)
  have hb : Real.logb 2 a ≤ (3/2:ℝ)*Real.log a := by
    rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith only [mul_le_mul_of_nonneg_left h2.le (show 0 ≤ Real.log a by linarith)]
  have he := Nat.ceil_lt_add_one hf
  unfold repetitions
  push_cast
  linarith

theorem logarithmic_samples (hr : 16 ≤ R) (hd : 0 < δ)
    (hl : Real.log ((R:ℝ)+1) ≤ Real.log (1/δ)) :
    (R:ℝ) * Real.exp (-(samples R δ:ℝ)/32) ≤ δ ∧
    (samples R δ:ℝ) ≤ 200 * Real.log (1/δ) := by
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  have hp : 0 < (R:ℝ) := by linarith
  have h := (Real.log_le_log_iff (by positivity : 0 < (R:ℝ)+1) (by positivity)).mp hl
  have hm : (2:ℝ) ≤ (R:ℝ)/δ := by rw [← mul_one_div]; nlinarith
  have hh := repetitions_error (show 1 ≤ (R:ℝ)/δ by linarith)
  have hR := (Real.log_le_log hp (by linarith : (R:ℝ) ≤ (R:ℝ)+1)).trans hl
  constructor
  · exact (mul_le_mul_of_nonneg_left hh hp.le).trans_eq (by field_simp)
  · apply (repetitions_le hm).trans
    rw [Real.log_div hp.ne' hd.ne']
    rw [one_div,Real.log_inv] at hR ⊢
    linarith

end
end PaperMath.BoundedBlock
