module

public import PaperMath.Common.BridgeRecodeClasses
public import PaperMath.Common.DesignEquivalence

/-! Equations (N.3)–(N.4), using only the hypotheses for the original record. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Design
variable {ι ρ κ : Type*} [Fintype ι] {m : ℕ}

namespace Recode

theorem information_N4 (W : Workflow ι ρ m) (N : Matrix κ ι (ZMod 2))
    (he : ∀ j, Design.stages W.M W.stage j = Design.stages N W.stage j) :
    let V := replace W N
    W.phi = V.phi ∧ W.psi = V.psi ∧
    workflowTker W.M W.stage = workflowTker N W.stage ∧
    (W.Regime ↔ V.Regime) ∧ (W.Matched ↔ V.Matched) ∧
    (W.Matched → W.Regime →
      comparable (classes W).ad (classes V).ad ∧
      comparable (classes W).pre (classes V).pre ∧
      comparable (classes W).lin (classes V).lin) := by
  intro V
  obtain ⟨h1,h2,h3⟩ := geometric_equal W.M N W.stage he
  have h4 : W.Regime ↔ V.Regime := regime_iff W.M N W.stage he W.δ
  refine ⟨h1,h2,h3,h4,Iff.rfl,fun hp hr => ?_⟩
  exact comparable_costs (Design.actual W hp hr) (Design.actual V hp (h4.mp hr))
    ⟨rfl,rfl,rfl,rfl,rfl⟩ he

/-- Arbitrary masks in A, including empty groups of checks. The lifted
basis preserves every attainable cost, whereas the block-diagonal record
has the same stage geometry and the universal comparison (N.4). -/
theorem diagonal_N4 [Fintype ρ] (W : Workflow ι ρ m)
    (hp : W.Matched) (hr : W.Regime) :
    let P := replace W (Design.stacked W.M W.stage)
    let V := replace W (diagonal W.M W.stage)
    classes W = classes P ∧ (∀ v, Limited.family W v = Limited.family P v) ∧
    V.Regime ∧ V.Matched ∧
    comparable (classes W).ad (classes V).ad ∧
    comparable (classes W).pre (classes V).pre ∧
    comparable (classes W).lin (classes V).lin := by
  obtain ⟨he,hc⟩ := same W _ (Design.full W.M W.stage).symm
  obtain ⟨_,_,_,h1,h2,h3⟩ := information_N4 W (diagonal W.M W.stage)
    (fun j => (diag_eq W.M W.stage j).symm)
  exact ⟨he,hc,h1.mp hr,h2.mp hp,h3 hp hr⟩

end Recode

end
end PaperMath.Bridge
