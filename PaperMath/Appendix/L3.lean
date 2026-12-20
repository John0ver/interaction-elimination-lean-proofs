module

public import PaperMath.Common.GraphFee

/-! Proposition L.3. Explicit constants for the uniform comparisons. The lower estimate is universal over ongoing ledgers, while the upper estimate supplies the actual plan. The profile version states the representation premises when taking infima. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees FixedLesson LinearStageExecution
variable {g : ℕ} {γ : ℝ}

theorem appendix_L3 (h : HighGirth D g) (hγ : 0 < γ) :
    let W := single D h.large hγ
    W.Matched ∧ GeometricConfidenceBranch r W.phi W.proposal W.residual W.L ∧
    (∀ x e, ∃ y, D.mulVec y = D.mulVec x ∧ y e ≠ x e) ∧
    (∀ f b, W.Presentation f b → lowerCoeff * γ * scale r ≤ Fees.worst f) ∧
    ∃ (P : Boundary D g) (A : W.Scheme P.spaces),
      P.bits ≤ 4*BCH.ell r^2 ∧ (∃ C : Mat P.bits n, P.H = C * D) ∧
      A.lesson = P.lesson ∧ W.Performance A (16*unitCost r) ∧
      Fees.worst (W.schemeProfile A) ≤ upperCoeff * γ * scale r := by
  obtain ⟨_,P,_⟩ := boundary_basis h.2.1.1.1 h.2.1.2.2.2.2
  obtain ⟨A,he,ha⟩ := h.plan hγ P
  exact ⟨matched h.pos hγ,h.branch hγ,h.2.1.2.2.1.unknown,lower_at_scale h hγ,
    P,A,h.size P,P.factor,he,ha,h.worst hγ P A⟩

theorem cost_L10 (h : HighGirth D g) (hγ : 0 < γ)
    (S : Classes (Fin r))
    (ho : ∀ f ∈ S.ongoing, Nonempty ((single D h.large hγ).Presentation f false))
    (P : Boundary D g) (A : (single D h.large hγ).Scheme P.spaces)
    (ha : (single D h.large hγ).schemeProfile A ∈ S.linear) :
    lowerCoeff * γ * scale r ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      S.lin ≤ upperCoeff * γ * scale r := by
  apply infimum_bounds S _ ha (h.worst hγ P A)
  intro f hf
  obtain ⟨T⟩ := ho f hf
  exact lower_at_scale h hγ f false T

end
end PaperMath.Graph
