module

public import PaperMath.Common.BridgeRetainApplication

/-! Exact strictness condition for the threshold just before equation (M.4). -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open SignatureCounting Interactive

namespace Retention
namespace Boundary

/-- With the paper's choice of η and h, strictness requires precisely
δ (32 M)^4 < 1. This equivalence needs no hypothesis on the fee. -/
theorem strict_height_iff {M : ℕ} (hM : 0 < M) {δ : ℝ} (hd : 0 < δ) :
    Real.log (1/δ)/(2*Real.log 7) < height (threshold M) δ ↔
      δ * (32 * (M:ℝ))^4 < 1 := by
  have hp : 0 < (32 * (M:ℝ)) := by positivity
  have hk : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have ht : 0 < threshold M := by unfold threshold; positivity
  change _ < Real.log ((threshold M)^2/δ) / Real.log 7 ↔ _
  rw [div_lt_div_iff₀ (by positivity) hk,
    ← Real.log_lt_log_iff (by positivity : 0 < δ * (32 * (M:ℝ))^4) (by norm_num : (0:ℝ) < 1),
    Real.log_one, Real.log_mul hd.ne' (pow_pos hp 4).ne', Real.log_pow,
    Real.log_div (pow_pos ht 2).ne' hd.ne', Real.log_pow, threshold,
    Real.log_inv, one_div, Real.log_inv]
  norm_num
  constructor
  · intro h
    by_contra! hc
    linarith only [h, mul_nonneg hc hk.le]
  · intro h
    linarith [mul_neg_of_neg_of_pos h hk]

end Boundary
end Retention

end
end PaperMath.Bridge
