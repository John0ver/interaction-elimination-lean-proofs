module

public import PaperMath.Common.BridgeGraph
public import PaperMath.Common.BridgeProduct

/-! Table on p. 97. Carry the same short labels through all charged histories of the graph examples, also with arbitrary past masks. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees LinearStageExecution
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

theorem Taught.hard {W : Workflow ι ρ m} {V : Spaces W.stage}
    {D : LinearStageLessons.Data W.M W.stage V}
    {P : Strategy W (Rows W V → ZMod 2)} (hp : Taught W D P)
    (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    P.Capped (Correction.hardCap (Fintype.card ι) W.L) ∧ P.fees ∈ (Limited.product W).linear :=
  ⟨fun b x z => (hp.capped b x z).trans (Limited.product_bound W hl),hp.product hl⟩

namespace CostTable
open Graph
variable {r n g : ℕ} {γ : ℝ}

theorem graph {D : Matrix (Fin n) (Fin r) (ZMod 2)} (h : HighGirth D g) (hγ : 0 < γ) :
    let W := single D h.large hγ
    let S := classes W
    ∃ (P : Boundary D g) (A : Strategy W (Rows W P.spaces → ZMod 2)),
      P.bits ≤ 4 * BCH.ell r^2 ∧ Taught W P.lesson A ∧
      A.Capped (Correction.hardCap (Fintype.card (Fin r)) W.L) ∧
      A.fees ∈ (Limited.product W).linear ∧
      lowerCoeff * γ * scale r ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      worst A.fees ≤ upperCoeff * γ * scale r := by
  obtain ⟨⟨hl,ha,hp,_⟩,P,A,hB,hT,hu⟩ := cost_L10 h hγ
  obtain ⟨hc,hm⟩ := hT.hard (h.access hγ).1
  exact ⟨P,A,hB,hT,hc,hm,hl,ha,hp,hu⟩

theorem masked (F : Family m r) (hγ : 0 < γ) :
    let W := F.job hγ
    let S := classes W
    ∃ (P : F.Checks) (A : Strategy W (Rows W (F.checked P).spaces → ZMod 2)),
      F.bits P ≤ m * (4 * BCH.ell r^2) ∧
      Taught W ((F.checked P).lesson (F.legal P)) A ∧
      A.Capped (Correction.hardCap (1+m*r) W.L) ∧
      A.fees ∈ (Limited.product W).linear ∧
      lowerCoeff * γ * fullScale m r ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      worst A.fees ≤ upperCoeff * γ * fullScale m r := by
  obtain ⟨⟨hl,ha,hp,_⟩,P,A,hB,hT,hu⟩ := cost_L19 F hγ
  obtain ⟨hc,hm⟩ := hT.hard (F.access hγ).1
  refine ⟨P,A,hB,hT,?_,hm,hl,ha,hp,hu⟩
  simpa using hc

end CostTable

end
end PaperMath.Bridge
