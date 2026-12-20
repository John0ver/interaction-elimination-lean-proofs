module

public import PaperMath.Appendix.F1

/-! Proposition 4.5. Use the rational residual certificates from K.1
block by block. The access estimate is independent of regime (2.8). -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open FixedLesson LinearStageExecution Observation
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

abbrev widthIndex (j : Fin m) := {i // (W.stage i).val = j.val}

def RationalChecks (V : Spaces W.stage) : Prop :=
  ∀ j, V j ≤ space W.M W.stage j ∧
    ∃ q : W.widthIndex j → ℚ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      IsCertificate 0 (orthogonal (V j) : Set (W.widthIndex j → ZMod 2)) (fun i => (q i : ℝ)) ∧
      (Module.finrank (ZMod 2) (V j) : ℝ) + certificateMass (fun i => (q i : ℝ)) ≤
        tau 0 (orthogonal (space W.M W.stage j) : Set (W.widthIndex j → ZMod 2)) +
          3 * residualScale (stageWidth W.stage j)

theorem rational_family : ∃ V : Spaces W.stage, W.RationalChecks V := by
  choose V q hv hq hcert hcost using fun j : Fin m =>
    exists_residual_rational_subspace (space W.M W.stage j)
  exact ⟨V,fun j => ⟨hv j,q j,hq j,hcert j,hcost j⟩⟩

theorem residual_cost {V : Spaces W.stage} (hv : W.RationalChecks V) :
    ∑ j, linearObjective (V j) ≤ W.residual + 3 * W.uSum := by
  unfold residual workflowTker uSum U
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨q,_,hq,he⟩ := (hv j).2
  exact le_trans (add_le_add le_rfl (tau_le_certificate hq)) he

theorem residual_lesson (hp : W.Access (W.residual + W.uSum)) :
    ∃ (V : Spaces W.stage) (P : W.Scheme V), W.RationalChecks V ∧
      W.Performance P (W.residual + W.uSum) := by
  obtain ⟨V,hv⟩ := W.rational_family
  have hn : 0 ≤ W.residual := workflowTker_nonneg _ _
  obtain ⟨P,hP⟩ := W.build_lesson (by linarith [W.one_le_uSum]) hp V (fun j => (hv j).1)
    (by linarith [W.residual_cost hv,W.one_le_uSum])
  exact ⟨V,P,hv,hP⟩

theorem comparison_47 :
    W.γ / 2048 * (W.residual + W.uSum) ≤ W.γ / 8 * W.psi ∧
    W.γ * W.psi ≤ 3 * W.γ * (W.residual + W.uSum) := by
  have h := residual_sum W.M W.stage
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 W.γpos.le]
  · have ht : 0 ≤ W.residual := workflowTker_nonneg _ _
    linarith only [mul_le_mul_of_nonneg_left h.2 W.γpos.le,mul_nonneg W.γpos.le ht]

theorem approximation_47 {K k : ℝ} (hu : K ≤ constant * W.γ * (W.residual + W.uSum))
    (hl : W.γ / 8 * W.psi ≤ k) :
    K ≤ 2048 * constant * k := by
  linarith only [hu,mul_le_mul_of_nonneg_left (W.comparison_47.1.trans hl) constant_pos.le]

theorem proposition_45 (hp : W.Access (W.residual + W.uSum)) :
    0 < constant ∧
    (W.γ / 2048 * (W.residual + W.uSum) ≤ W.γ / 8 * W.psi ∧
      W.γ * W.psi ≤ 3 * W.γ * (W.residual + W.uSum)) ∧
    ∃ (V : Spaces W.stage) (P : W.Scheme V), W.RationalChecks V ∧
      W.Performance P (W.residual + W.uSum) ∧
      (∀ (f : Profile ι) (b : Bool), W.LinearPresentation f b →
        W.γ / 8 * W.psi ≤ worst f ∧
        worst (W.schemeProfile P) ≤ 2048 * constant * worst f) ∧
      ∀ S : Classes ι, W.Presented S → S.linear.Nonempty →
        W.γ / 8 * W.psi ≤ S.lin ∧
        worst (W.schemeProfile P) ≤ 2048 * constant * S.lin := by
  obtain ⟨V,P,hv,hP⟩ := W.residual_lesson hp
  have hu := Performance.worst_le W hP
  refine ⟨constant_pos,W.comparison_47,V,P,hv,hP,?_,?_⟩
  · intro f b T
    have hl := W.access_linear_lower hp f b T
    exact ⟨hl,W.approximation_47 hu hl⟩
  · intro S hs hne
    have hl : W.γ / 8 * W.psi ≤ S.lin := by
      apply lower hne
      intro f hf
      obtain ⟨T⟩ := hs.linear f hf
      exact W.access_linear_lower hp _ _ T
    exact ⟨hl,W.approximation_47 hu hl⟩

end
end PaperMath.Fees.Workflow
