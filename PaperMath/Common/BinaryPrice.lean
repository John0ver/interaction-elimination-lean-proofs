module

public import PaperMath.Common.BinaryOptimal

/-! O.1. Explicit non-asymptotic constants for the error exp(-L), and comparison with one noiseless bit in any fixed price window. -/
@[expose] public section
namespace PaperMath.Design.OneBit
noncomputable section
open scoped Classical
open Bridge Transcript Transcript.Protocol BSC Observation MeasureTheory


open scoped ENNReal
variable {p δ L w γ : ℝ} (hp : 1/8 ≤ p ∧ p ≤ 3/8)

include hp

theorem finite_bounds (hd : 0 < δ) (he : δ ≤ 1/8) :
    optimum p δ ≠ ∞ ∧
    7 * Real.log (1/δ) / (16 * Real.log 7) ≤ (optimum p δ).toReal ∧
    (optimum p δ).toReal ≤ 100 * Real.log (1/δ) := by
  obtain ⟨hl,hu⟩ := optimal hp hd he
  have hf := ne_of_lt (hu.trans_lt ENNReal.ofReal_lt_top)
  have hl0 : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  refine ⟨hf,?_,?_⟩
  · exact (ENNReal.toReal_ofReal (by positivity :
      0 ≤ 7 * Real.log (1/δ) / (16 * Real.log 7))).symm.le.trans
        (ENNReal.toReal_mono hf hl)
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

theorem exponential (hL : Real.log 8 ≤ L) :
    optimum p (Real.exp (-L)) ≠ ∞ ∧
    7 * L / (16 * Real.log 7) ≤ (optimum p (Real.exp (-L))).toReal ∧
    (optimum p (Real.exp (-L))).toReal ≤ 100 * L := by
  have he : Real.exp (-L) ≤ 1/8 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num)
      ((Real.exp_log (by norm_num : (0:ℝ)<8)).symm.le.trans (Real.exp_le_exp.mpr hL))
  simpa only [one_div,Real.log_inv,Real.log_exp,neg_neg] using
    finite_bounds hp (Real.exp_pos (-L)) he

theorem price_window {a b : ℝ} (hL : Real.log 8 ≤ L) (hw : 0 ≤ w)
    (hl : a*γ ≤ w*L) (hu : w*L ≤ b*γ) :
    7 * (a*γ) / (16 * Real.log 7) ≤ w * (optimum p (Real.exp (-L))).toReal ∧
    w * (optimum p (Real.exp (-L))).toReal ≤ 100 * (b*γ) := by
  obtain ⟨_,h₁,h₂⟩ := exponential hp hL
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hw)
    rw [← mul_div_assoc,show w * (7 * L) = 7 * (w * L) by ring]
    exact div_le_div_of_nonneg_right (by linarith)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  · linarith only [mul_le_mul_of_nonneg_left h₂ hw,hu]

theorem matched (hL : Real.log 8 ≤ L) (hw : 0 < w)
    (hm : γ/2 ≤ w*L ∧ w*L ≤ 2*γ) :
    7 * γ / (32 * Real.log 7) ≤ w * (optimum p (Real.exp (-L))).toReal ∧
    w * (optimum p (Real.exp (-L))).toReal ≤ 200 * γ := by
  obtain ⟨h₁,h₂⟩ := price_window hp hL hw.le
    (by linarith [hm.1] : (1/2)*γ ≤ w*L) hm.2
  exact ⟨(by convert h₁ using 1; ring), by linarith⟩

end
end PaperMath.Design.OneBit
