module

public import PaperMath.Common.CappedGeometricPlan
public import PaperMath.Appendix.D2

/-! Initial record costs before absorbing the proposal term in J.24. -/
@[expose] public section
namespace PaperMath.GeometricStageExecution
noncomputable section
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}
local instance feeStateEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

namespace Plan
variable {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {δ w γ T : ℝ}

def meanFee (P : Plan A stage δ) (w γ : ℝ) (x : ι → ZMod 2) :=
  γ * ((∑ j, (P.lesson j).bits : ℕ) : ℝ) + w *
    ∑ z, P.recordLaw (P.encode (A.mulVec x)) x z * (P.recordCalls (P.encode (A.mulVec x)) z : ℝ)

theorem raw_fee (P : Plan A stage δ) (hR : 1 ≤ Fintype.card ι)
    (hw : 0 ≤ w) (hg : 0 ≤ γ) (hL : 0 ≤ Real.log (1/δ))
    (hp : w * Real.log (1/δ) ≤ 2 * γ)
    (ht : 1 ≤ T) (hphi : workflowPhi A stage ≤ T)
    (ha : RankSums.P (stageWidth stage) ≤ 16 * Real.log (1/δ) * T) (x : ι → ZMod 2) :
    P.meanFee w γ x ≤ (10 + 38*2^34) * γ * T := by
  have hu := P.record_expected_calls x
  rw [D2.sum_stage_bounds A stage δ hR] at hu
  have hb := P.total_bits.trans (mul_le_mul_of_nonneg_left hphi (by norm_num))
  apply le_trans _ (D2Fee.geometric_branch hR ht ha hw hg hp)
  apply add_le_add (mul_le_mul_of_nonneg_left hb hg)
  rw [mul_comm (2^34:ℝ) w,mul_assoc w]
  apply mul_le_mul_of_nonneg_left _ hw
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hphi (by positivity)) le_rfl) le_rfl

end Plan
end
end PaperMath.GeometricStageExecution
