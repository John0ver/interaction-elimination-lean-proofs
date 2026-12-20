module

public import PaperMath.Common.BridgeLimitedCell
public import PaperMath.Common.BridgeChainLimit
public import PaperMath.Common.BridgeCells

/-! Realize a single initial teaching policy satisfying all block guarantees jointly with the deterministic cap on its actual ledger. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol GeometricStageExecution
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

def allowance (W : Workflow ι ρ m) := Fintype.card ι * C2.observationRate (Fintype.card ι) W.L

namespace Cells
variable (D : Cells W M)

theorem limited_block (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (t : M) (j : Fin m) (y : ι → ZMod 2) :
    ∃ P : Program (Block W.stage j) (Word W j),
    P.Cap (stageWidth W.stage j * C2.observationRate (Fintype.card ι) W.L) ∧ ∀ x ∈ D.cell t j y,
    Performs P (W.p ∘ loc W j) (observedBits x) x (W.δ / m) (D.cost j) :=
  limited_cell _ _ (fun i => W.noise i.val) W.large (count W).1 (count W).2
    (W.nonempty j) (Fintype.card_subtype_le _) W.δpos hL (D.cert t j y)

theorem bounded [Fintype M] (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    ∃ P : Strategy W M, P.width = D.width ∧ P.encode = D.encode ∧ P.Capped (allowance W) ∧ P.Safe ∧
      ∀ x b, P.fees x b ≤ W.γ * D.width + W.w * ∑ j, D.cost j := by
  choose P hu hp using D.limited_block hL
  let B := D.code.teaching (W := W) D.encode P
  have hl : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
  have hc (j) : 0 ≤ D.cost j := cell_bound_nonneg (D.nonneg j) hl
  have ht := B.capped (d := fun j =>
    (stageWidth W.stage j:ℝ) * C2.observationRate (Fintype.card ι) W.L) hu
  rw [← Finset.sum_mul,← Nat.cast_sum,stageWidth_sum] at ht
  refine ⟨B.policy,rfl,rfl,ht,B.performance (fun _ => div_nonneg W.δpos.le (Nat.cast_nonneg _))
    hc (evenly W).le ?_⟩
  exact fun x j => hp _ _ _ _ (D.fits x j)

end Cells

end
end PaperMath.Bridge
