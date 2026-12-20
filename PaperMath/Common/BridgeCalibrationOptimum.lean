module

public import PaperMath.Common.BridgeFixed
public import PaperMath.Appendix.FCalibration

/-! F.47. Linear optimum with a calibration coordinate and arbitrary masks. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson Calibration


namespace Calibrated
variable {m r : ℕ} {γ : ℝ} (B : BCH.Setup m r γ)
    (C : BCH.Code r) (Q : Mask m r C.h) (a : Coeff m C.h)

/-- The comparison after F.47, taking the infimum over all admissible
linear fees. The upper bound uses exactly the displayed masked rows. -/
theorem linear_infimum :
    let W := job B C.H Q a
    let S := classes W
    let T := 1 + (m:ℝ) * residualScale r
    γ * T / 1024 ≤ S.lin ∧ S.lin ≤ constant * γ * T ∧
    ∃ f ∈ S.linear, S.lin ≤ worst f ∧ worst f ≤ 1024 * constant * S.lin := by
  intro W S T
  have hp := Calibration.matched B C.H Q a
  have ha : W.Access T :=
    W.access_of_regime hp (Calibration.regime B C Q a) (by
      unfold T
      linarith only [(Calibration.bounds B C Q a).2.1])
  have ht : 1 ≤ T := by
    rw [show T = W.uSum from (job_U B C.H Q a).symm]
    exact W.one_le_uSum
  have hc : (∑ j, linearObjective (spaces C.H m j)) ≤ 4 * T :=
    (Calibration.charge (m := m) C B.pos).trans (by unfold T; linarith)
  obtain ⟨P,hP,hf⟩ := taught_access W (raw C.H Q a C.independent) ht ha hc
  have low (f) (h : f ∈ S.linear) : γ * T / 1024 ≤ worst f := by
    obtain ⟨Z⟩ := (presented W).linear f h
    rw [show T = W.uSum from (job_U B C.H Q a).symm]
    exact Z.U_lower hp.1 ha.1
  have hl : γ * T / 1024 ≤ S.lin := Fees.lower ⟨_,hP.member⟩ low
  have hi : S.lin ≤ worst P.fees := Fees.upper low hP.member
  have hu : worst P.fees ≤ constant * γ * T := hf
  exact ⟨hl,hi.trans hu,P.fees,hP.member,hi,by
    linarith only [hu,mul_le_mul_of_nonneg_left hl constant_pos.le]⟩

end Calibrated

end
end PaperMath.Bridge
