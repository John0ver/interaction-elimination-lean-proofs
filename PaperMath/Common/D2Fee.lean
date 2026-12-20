module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Scalar fee absorption in D.2, after the actual reached-stage costs have
been summed. The price and geometric-branch hypotheses are explicit. -/
@[expose] public section
namespace PaperMath
namespace D2Fee

theorem geometric_branch {R : ℕ} {Phi P L w gamma : ℝ}
    (hR : 1 ≤ R) (hPhi : 1 ≤ Phi) (hP : P ≤ 16 * L * Phi)
    (hw : 0 ≤ w) (hgamma : 0 ≤ gamma) (hprice : w * L ≤ 2 * gamma) :
    gamma * (10 * Phi) + (2 ^ 34 : ℝ) * w *
        (2 * L * Phi + P + L / (R : ℝ) ^ 2) ≤
      (10 + 38 * 2 ^ 34 : ℝ) * gamma * Phi := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
  have hRPhi : (1 : ℝ) ≤ (R : ℝ) ^ 2 * Phi := by nlinarith
  have hfall : w * L / (R : ℝ) ^ 2 ≤ 2 * gamma * Phi := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hRPhi hgamma]
  have hproposal := mul_le_mul_of_nonneg_left hP hw
  have hcert := mul_le_mul_of_nonneg_right hprice (show 0 ≤ Phi by linarith)
  have htotal : w * (2 * L * Phi + P + L / (R : ℝ) ^ 2) ≤ 38 * gamma * Phi := by
    rw [mul_add, mul_add, ← mul_div_assoc]
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left htotal (by norm_num : (0 : ℝ) ≤ 2 ^ 34)
  nlinarith

theorem bounded_block_branch {R Phi gamma : ℝ}
    (hR : R ≤ 4 * Phi) (hgamma : 0 ≤ gamma) :
    112 * gamma * R ≤ 448 * gamma * Phi := by
  nlinarith [mul_le_mul_of_nonneg_left hR hgamma]

end D2Fee
end PaperMath
