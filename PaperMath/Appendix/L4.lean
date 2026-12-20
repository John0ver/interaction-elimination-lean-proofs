module

public import PaperMath.Common.GraphBlockCost

/-! Corollary L.4. All masks and the stage-dependent graph bases are fixed in advance. The encoder sees only the original records. Correct prefix subtraction recovers the desired syndrome, and the first bit uses only fresh observations. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees LinearStageExecution
variable {m : ℕ} {γ : ℝ} (F : Family m r)

theorem appendix_L4 (hγ : 0 < γ) :
    let W := F.job hγ
    W.Matched ∧
    GeometricConfidenceBranch (Fintype.card (World m r)) W.phi W.proposal W.residual W.L ∧
    (∀ x i, ∃ y, W.M.mulVec y = W.M.mulVec x ∧ y i ≠ x i) ∧
    (∀ f b, W.Presentation f b → lowerCoeff * γ * fullScale m r ≤ worst f) ∧
    ∃ (P : F.Checks) (A : W.Scheme (F.checked P).spaces),
      F.bits P ≤ m * (4*BCH.ell r^2) ∧ A.lesson = (F.checked P).lesson (F.legal P) ∧
      A.Votes 0 ∧ W.Performance A (16*calibrated m r) ∧
      worst (W.schemeProfile A) ≤ upperCoeff * γ * fullScale m r := by
  obtain ⟨P⟩ := F.checks
  obtain ⟨A,he,hv,hp⟩ := F.plan P hγ
  refine ⟨F.matched hγ,F.branch hγ,?_,F.lower hγ,P,A,F.bits_bound P,he,hv,hp,F.upper hγ P A⟩
  intro x i
  obtain ⟨y,hy,_,hi⟩ := F.unknown x i
  exact ⟨y,hy,hi⟩

theorem cost_L19 (hγ : 0 < γ) (S : Classes (World m r))
    (ho : ∀ f ∈ S.ongoing, Nonempty ((F.job hγ).Presentation f false))
    (P : F.Checks) (A : (F.job hγ).Scheme (F.checked P).spaces)
    (ha : (F.job hγ).schemeProfile A ∈ S.linear) :
    lowerCoeff * γ * fullScale m r ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      S.lin ≤ upperCoeff * γ * fullScale m r := by
  apply infimum_bounds S _ ha (F.upper hγ P A)
  intro f hf
  obtain ⟨T⟩ := ho f hf
  exact F.lower hγ f false T

end
end PaperMath.Graph
