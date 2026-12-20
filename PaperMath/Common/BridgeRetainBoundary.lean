module

public import PaperMath.Common.BridgeRetainApplication

/-! Threshold check for the first paragraph of Appendix M, following the case split in B.3. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter RetainedAccounting FiniteConditioning SignatureCounting Interactive


namespace Retention



namespace Boundary

def risk : ℝ := 1 / 2^24

theorem log_risk : Real.log (1/risk) = 24 * Real.log 2 := by
  rw [risk,one_div,one_div,inv_inv,Real.log_pow]
  norm_num

theorem risk_bounds : 16 ≤ Real.log (1/risk) ∧ Real.log (1/risk) ≤ 32 := by
  rw [log_risk]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem count_four {ℓ : ℕ} (hl : 0 < ℓ) (m : ℕ) : 4 ≤ countBound ℓ m := by
  have h : 2^2 ≤ (2:ℕ)^(ℓ+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact h.trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega)))

/-- At this risk the claimed strict height bound is reversed for every
positive cutoff, even at the smallest possible signature bound. -/
theorem reversed {k : ℝ} (hk : 1/16 < k) (m : ℕ) :
    height (threshold (countBound (cutoff k) m)) risk < Real.log (1/risk)/(2*Real.log 7) := by
  let M := countBound (cutoff k) m
  have hM : (4:ℝ) ≤ M := by exact_mod_cast count_four (cutoff_bounds hk).1 m
  have hp : 0 < (M:ℝ) := by linarith
  have hM' : 2 * Real.log 2 ≤ Real.log M := by
    have hh := Real.log_le_log (by norm_num) hM
    rwa [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at hh
  have he : Real.log ((threshold M)^2/risk) =
      Real.log (1/risk) - 2 * Real.log 32 - 2 * Real.log M := by
    have hd : 0 < risk := by norm_num [risk]
    unfold threshold
    rw [Real.log_div (by positivity) hd.ne',Real.log_pow,Real.log_inv,
      Real.log_mul (by norm_num) hp.ne',one_div,Real.log_inv]
    norm_num
    ring
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  change Real.log ((threshold M)^2/risk) / Real.log 7 < _
  rw [he,log_risk,show (32:ℝ) = 2^5 by norm_num,Real.log_pow,Nat.cast_ofNat,
    div_lt_div_iff₀ h7 (by positivity)]
  have hh : 2 * (24 * Real.log 2 - 2 * (5 * Real.log 2) - 2 * Real.log M) <
      24 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [mul_lt_mul_of_pos_right hh h7]

end Boundary
end Retention

end
end PaperMath.Bridge
