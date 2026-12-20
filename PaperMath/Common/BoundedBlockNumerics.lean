module

public import PaperMath.Common.C2Numerics

@[expose] public section
namespace PaperMath
namespace BoundedBlock
noncomputable section

/-- The exact logarithmic count used in B.6; only its mathematical value matters. -/
def exponent (R : ℕ) (delta : ℝ) : ℕ := Nat.ceil (Real.logb 2 ((R : ℝ) / delta))
def samples (R : ℕ) (delta : ℝ) : ℕ := 32 * exponent R delta + 1

theorem samples_pos (R : ℕ) (delta : ℝ) : 0 < samples R delta := by
  unfold samples
  omega

theorem samples_odd (R : ℕ) (delta : ℝ) : Odd (samples R delta) := by
  refine ⟨16 * exponent R delta, ?_⟩
  unfold samples
  omega

theorem confidence_facts {R : ℕ} {delta : ℝ} (hR : 16 ≤ R) (hd : 0 < delta)
    (hL : 8 * Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) :
    delta ≤ 1 ∧ 33 / 2 ≤ Real.log (1 / delta) ∧
      Real.log (R : ℝ) ≤ Real.log (1 / delta) / 8 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR16 : (16 : ℝ) ≤ R := by exact_mod_cast hR
  have hlR := Real.log_le_log hR0 (show (R : ℝ) ≤ (R : ℝ) + 1 by linarith)
  have hl16 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hR16
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [h16] at hl16
  have hLpos : 0 < Real.log (1 / delta) := by linarith [two_thirds_lt_log_two]
  have hdelta : delta ≤ 1 := by
    have hlog : Real.log delta ≤ 0 := by
      rw [one_div, Real.log_inv] at hLpos
      linarith
    have he := Real.exp_le_exp.mpr hlog
    simpa only [Real.exp_log hd, Real.exp_zero] using he
  exact ⟨hdelta, by linarith [two_thirds_lt_log_two], by linarith⟩

/-- B.57, including the intermediate exponential of the integer exponent. -/
theorem coordinate_error_bound {R : ℕ} {delta : ℝ} (hR : 16 ≤ R) (hd : 0 < delta)
    (hL : 8 * Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) :
    Real.exp (-(samples R delta : ℝ) / 32) ≤ Real.exp (-(exponent R delta : ℝ)) ∧
      Real.exp (-(exponent R delta : ℝ)) ≤ delta / (R : ℝ) := by
  obtain ⟨hd1, _, _⟩ := confidence_facts hR hd hL
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have ha : 1 ≤ (R : ℝ) / delta := (le_div_iff₀ hd).mpr (by linarith)
  have hb0 : 0 ≤ Real.logb 2 ((R : ℝ) / delta) := Real.logb_nonneg (by norm_num) ha
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  have heq : Real.logb 2 ((R : ℝ) / delta) * Real.log 2 = Real.log ((R : ℝ) / delta) := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2pos.ne']
  have hceil := Nat.le_ceil (Real.logb 2 ((R : ℝ) / delta))
  have hlog : Real.log ((R : ℝ) / delta) ≤ (exponent R delta : ℝ) := by
    change _ ≤ (Nat.ceil (Real.logb 2 ((R : ℝ) / delta)) : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hlog2le hb0]
  constructor
  · apply Real.exp_le_exp.mpr
    simp only [samples, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  · calc
      _ ≤ Real.exp (-Real.log ((R : ℝ) / delta)) := Real.exp_le_exp.mpr (by linarith)
      _ = delta / (R : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (div_pos hR0 hd)]
        simp only [inv_div]

/-- B.58, preserving both displayed intermediate bounds and the exact 56. -/
theorem samples_bounds {R : ℕ} {delta : ℝ} (hR : 16 ≤ R) (hd : 0 < delta)
    (hL : 8 * Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) :
    let L := Real.log (1 / delta)
    (exponent R delta : ℝ) ≤ (L + Real.log (R : ℝ)) / Real.log 2 + 1 ∧
      (L + Real.log (R : ℝ)) / Real.log 2 + 1 ≤ 27 * L / 16 + 1 ∧
      (samples R delta : ℝ) ≤ 54 * L + 33 ∧ 54 * L + 33 ≤ 56 * L := by
  dsimp only
  obtain ⟨hd1, hLbig, hlR⟩ := confidence_facts hR hd hL
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have ha : 1 ≤ (R : ℝ) / delta := (le_div_iff₀ hd).mpr (by linarith)
  have hb0 : 0 ≤ Real.logb 2 ((R : ℝ) / delta) := Real.logb_nonneg (by norm_num) ha
  have hlog2pos : 0 < Real.log (2 : ℝ) := by linarith [two_thirds_lt_log_two]
  have hlog : Real.log ((R : ℝ) / delta) = Real.log (1 / delta) + Real.log (R : ℝ) := by
    rw [Real.log_div hR0.ne' hd.ne', one_div, Real.log_inv]
    ring
  have ht : (exponent R delta : ℝ) ≤
      (Real.log (1 / delta) + Real.log (R : ℝ)) / Real.log 2 + 1 := by
    have hc := (Nat.ceil_lt_add_one hb0).le
    simpa only [exponent, Real.logb, hlog] using hc
  have hratio : (Real.log (1 / delta) + Real.log (R : ℝ)) / Real.log 2 ≤
      27 * Real.log (1 / delta) / 16 := by
    apply (div_le_iff₀ hlog2pos).mpr
    have hm := mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
      (by linarith : 0 ≤ Real.log (1 / delta))
    nlinarith
  refine ⟨ht, by linarith, ?_, by linarith⟩
  simp only [samples, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

end
end BoundedBlock
end PaperMath
