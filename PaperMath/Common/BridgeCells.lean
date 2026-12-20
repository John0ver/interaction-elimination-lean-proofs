module

public import PaperMath.Common.BridgeCodec
public import PaperMath.Common.BridgeCell

/-! Record-only cell lessons. The tests depend on the public message and already submitted prefix. The true block enters only the response law and the safety proof. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol GeometricStageExecution
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

structure Cells (W : Workflow ι ρ m) (M : Type*) where
  width : ℕ
  code : Codec M width
  encode : (ρ → ZMod 2) → M
  cell : M → ∀ j : Fin m, (ι → ZMod 2) → Set (Word W j)
  mass : Fin m → ℝ
  nonneg : ∀ j, 0 ≤ mass j
  fits : ∀ x (j : Fin m), currentRestriction W.stage j.val x ∈
    cell (encode (W.M.mulVec x)) j (knownPrefix W.stage x j.val)
  cert : ∀ t j y z, z ∈ cell t j y → tau z (cell t j y) ≤ mass j

namespace Cells
variable (D : Cells W M)

def cost (j : Fin m) := FiniteCellExecution.callBound (stageWidth W.stage j)
  (Fintype.card ι) (D.mass j) W.L

theorem block (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (t : M) (j : Fin m) (y : ι → ZMod 2) :
    ∃ P : Program (Block W.stage j) (Word W j), ∀ x ∈ D.cell t j y,
    Performs P (W.p ∘ loc W j) (observedBits x) x (W.δ / m) (D.cost j) :=
  cell_program _ _ (fun i => W.noise i.val) W.large (count W).1 (count W).2
    (Fintype.card_subtype_le _) W.δpos hL (D.cert t j y)

theorem realize (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    ∃ P : Strategy W M, P.width = D.width ∧ P.encode = D.encode ∧ P.Safe ∧
      ∀ x b, P.fees x b ≤ W.γ * D.width + W.w * ∑ j, D.cost j := by
  choose P hp using D.block hL
  let B := D.code.teaching (W := W) D.encode P
  have hl : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
  have hc (j) : 0 ≤ D.cost j := cell_bound_nonneg (D.nonneg j) hl
  refine ⟨B.policy,rfl,rfl,B.performance (fun _ => div_nonneg W.δpos.le (Nat.cast_nonneg _))
    hc (evenly W).le ?_⟩
  exact fun x j => hp _ _ _ _ (D.fits x j)

end Cells

end
end PaperMath.Bridge
