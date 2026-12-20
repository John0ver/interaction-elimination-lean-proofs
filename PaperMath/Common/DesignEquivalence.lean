module

public import PaperMath.Common.DesignDiagonal
public import PaperMath.Common.DesignRatios

/-! N.3–N.4. Only stage spaces enter the three geometric quantities. A common partition and risk then put both designs in precisely the same confidence regime. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open Fees LinearStageExecution
variable {ι ρ κ : Type*} [Fintype ι] {m : ℕ}

variable (A : Matrix ρ ι (ZMod 2)) (B : Matrix κ ι (ZMod 2)) (s : ι → Fin m)

theorem geometric_equal (h : ∀ j, stages A s j = stages B s j) :
    workflowPhi A s = workflowPhi B s ∧ workflowG A s = workflowG B s ∧
    workflowTker A s = workflowTker B s := by
  have he (j : Fin m) :
      stageKnowledge (rowSpace A) s j.val = stageKnowledge (rowSpace B) s j.val := h j
  simp only [workflowPhi,workflowG,workflowTker,he,and_self]

theorem regime_iff (h : ∀ j, stages A s j = stages B s j) (δ : ℝ) :
    D2.Regime A s δ ↔ D2.Regime B s δ := by
  obtain ⟨hp,_,ht⟩ := geometric_equal A B s h
  rw [D2.Regime,D2.Regime,hp,ht]

theorem diagonal_regime [Fintype ρ] (δ : ℝ) :
    (D2.Regime A s δ ↔ D2.Regime (stacked A s) s δ) ∧
    (D2.Regime A s δ ↔ D2.Regime (diagonal A s) s δ) :=
  ⟨regime_iff _ _ _ (fun j => (stage_equivalence A s j).1) δ,
    regime_iff _ _ _ (fun j => (diag_eq A s j).symm) δ⟩

def comparable (x y : ℝ) := factor⁻¹ * y ≤ x ∧ x ≤ factor * y

theorem compare_pair {x y u : ℝ}
    (hl : small * u ≤ x) (hu : x ≤ D2.feeConstant * u)
    (hl' : small * u ≤ y) (hu' : y ≤ D2.feeConstant * u) : comparable x y :=
  ⟨(inv_mul_le_iff₀ factor_pos).mpr (compare hu' hl),compare hu hl'⟩

theorem comparable_costs (D E : Candidate ι m) (hc : common D E)
    (h : ∀ j, stages D.W.M D.W.stage j = stages E.W.M D.W.stage j) :
    comparable D.S.ad E.S.ad ∧ comparable D.S.pre E.S.pre ∧ comparable D.S.lin E.S.lin := by
  obtain ⟨hs,_,_,hg,_⟩ := hc
  obtain ⟨hp,hq,_⟩ := geometric_equal _ _ _ h
  have he : E.W.phi = D.W.phi := by unfold Workflow.phi; rw [← hs,hp]
  have ht : E.W.psi = D.W.psi := by unfold Workflow.psi; rw [← hs,hq]
  obtain ⟨⟨a1,a2,a3⟩,⟨a4,a5⟩,_⟩ := instance_bounds D
  obtain ⟨⟨b1,b2,b3⟩,⟨b4,b5⟩,_⟩ := instance_bounds E
  rw [he,← hg] at b1 b3
  rw [ht,← hg] at b4 b5
  rw [mul_assoc] at a1 a3 a4 a5 b1 b3 b4 b5
  exact ⟨compare_pair a1 (a2.trans a3) b1 (b2.trans b3),
    compare_pair (a1.trans a2) a3 (b1.trans b2) b3,
    compare_pair a4 a5 b4 b5⟩

theorem appendix_N4 (D E : Candidate ι m) (hc : common D E)
    (he : ∀ j, stages E.W.M D.W.stage j =
        stages (diagonal D.W.M D.W.stage) D.W.stage j) :
    comparable D.S.ad E.S.ad ∧ comparable D.S.pre E.S.pre ∧ comparable D.S.lin E.S.lin :=
  comparable_costs D E hc fun j => ((he j).trans (diag_eq _ _ j)).symm

end
end PaperMath.Design
