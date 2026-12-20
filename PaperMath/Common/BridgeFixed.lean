module

public import PaperMath.Common.BridgePrescribed
public import PaperMath.Appendix.F1
public import PaperMath.Proposition45

/-! F.1 and 4.5 on the actual protocol classes. The workflow, labels and observation prices stay fixed when taking the infimum. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson LinearStageExecution
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

variable (W : Workflow ι ρ m)

theorem fixed_member {T : ℝ} (hp : W.Access T) (ht : 1 ≤ T)
    (V : Spaces W.stage) (hv : ∀ j, V j ≤ space W.M W.stage j)
    (hc : ∑ j, linearObjective (V j) ≤ 4 * T) :
    ∃ (D : LinearStageLessons.Data W.M W.stage V)
      (P : Strategy W (Rows W V → ZMod 2)),
      Taught W D P ∧ worst P.fees ≤ constant * W.γ * T := by
  obtain ⟨D⟩ := LinearStageLessons.exists_data W.M W.stage V hv
  exact ⟨D,taught_access W D ht hp hc⟩

theorem appendix_F1 [Fintype ρ] (hp : W.Access (W.d + W.uSum)) (C : W.Lifts) :
    let V := W.checkFamily C
    let S := classes W
    ∃ (D : LinearStageLessons.Data W.M W.stage V)
      (P : Strategy W (Rows W V → ZMod 2)),
      Taught W D P ∧ worst P.fees ≤ constant * W.γ * (W.d + W.uSum) ∧
      W.γ * W.uSum / 1024 ≤ S.lin ∧ S.lin ≤ worst P.fees ∧
      worst P.fees ≤ 1024 * constant * (1 + W.d / W.uSum) * S.lin := by
  have hd : 0 ≤ W.d := deficiency_nonneg _
  obtain ⟨D,P,hP,hf⟩ := fixed_member W hp (by linarith [W.one_le_uSum]) (W.checkFamily C)
    (W.checkFamily_legal C) (by linarith [W.checkFamily_cost C])
  have hl : ∀ f ∈ (classes W).linear, W.γ * W.uSum / 1024 ≤ worst f :=
    fun f h => ((presented W).linear f h).some.U_lower hp.2.1.1 hp.1
  have h := Fees.lower ⟨_,hP.member⟩ hl
  exact ⟨D,P,hP,hf,h,Fees.upper hl hP.member,W.nullity_ratio h hf⟩

theorem proposition_45 (hp : W.Access (W.residual + W.uSum)) :
    let S := classes W
    ∃ (V : Spaces W.stage) (D : LinearStageLessons.Data W.M W.stage V)
      (P : Strategy W (Rows W V → ZMod 2)),
      W.RationalChecks V ∧ Taught W D P ∧
      worst P.fees ≤ constant * W.γ * (W.residual + W.uSum) ∧
      W.γ / 8 * W.psi ≤ S.lin ∧ S.lin ≤ worst P.fees ∧
      worst P.fees ≤ 2048 * constant * S.lin := by
  obtain ⟨V,hv⟩ := W.rational_family
  have hn : 0 ≤ W.residual := workflowTker_nonneg _ _
  obtain ⟨D,P,hP,hf⟩ := fixed_member W hp (by linarith [W.one_le_uSum]) V
    (fun j => (hv j).1) (by linarith [W.residual_cost hv,W.one_le_uSum])
  have hl : ∀ f ∈ (classes W).linear, W.γ / 8 * W.psi ≤ worst f :=
    fun f h => W.access_linear_lower hp _ _ ((presented W).linear f h).some
  have h := Fees.lower ⟨_,hP.member⟩ hl
  exact ⟨V,D,P,hv,hP,hf,h,Fees.upper hl hP.member,W.approximation_47 hf h⟩

end
end PaperMath.Bridge
