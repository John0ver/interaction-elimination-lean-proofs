module

public import PaperMath.Common.BridgeKCell
public import PaperMath.Common.BridgeKWeights
public import PaperMath.Common.BridgeAllMain

/-! K.11–K.12. Construct a single lifted linear lesson with the supplied per-block weight vectors and its full cost before applying price assumptions. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson LinearStageExecution Transcript.Protocol GeometricStageExecution


namespace ResidualLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
    {V : Spaces W.stage}

variable (A : Weights W V) (D : LinearStageLessons.Data W.M W.stage V)

def anchor (W : Workflow ι ρ m) (j : Fin m) : W.widthIndex j :=
  Classical.choice (Fintype.card_pos_iff.mp (W.nonempty j))

def Prescribed (P : Strategy W (Rows W V → ZMod 2)) : Prop :=
  let C := linearCells W V D
  ∃ Y : (Rows W V → ZMod 2) → Frame W,
    P = (C.code.teaching C.encode Y).policy ∧
    ∀ t j y, Uses (C.cell t j y) (W.p ∘ loc W j) (A.vector j)
      (anchor W j) (Fintype.card ι) m W.δ (Y t j y)

theorem at_block (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (t : Rows W V → ZMod 2) (j : Fin m) (y : ι → ZMod 2) :
    let C := linearCells W V D
    ∃ P : Program (Block W.stage j) (Word W j),
      Uses (C.cell t j y) (W.p ∘ loc W j) (A.vector j)
        (anchor W j) (Fintype.card ι) m W.δ P ∧
      P.Cap (stageWidth W.stage j * C2.observationRate (Fintype.card ι) W.L) ∧
      ∀ x ∈ C.cell t j y, Performs P (W.p ∘ loc W j) (observedBits x) x (W.δ / m) (C.cost j) := by
  have h := cell (D.cell j (fun k => t ⟨j,k⟩) y) (W.p ∘ loc W j) (fun i => W.noise i.val)
    W.large (count W).1 (count W).2 (W.nonempty j) (Fintype.card_subtype_le _)
    W.δpos hL (A.vector j) (anchor W j) (translated A D j _ y)
  have he : certificateMass (A.vector j) = stageTau W.M W.stage j V := A.cost j
  rw [he] at h
  exact h

theorem raw (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    ∃ P : Strategy W (Rows W V → ZMod 2), Taught W D P ∧ Prescribed A D P ∧
      worst P.fees ≤ W.γ * size V + W.w * ((2^34:ℝ) *
        (W.L * mass V + W.proposal + W.L / (Fintype.card ι:ℝ)^2)) := by
  let C := linearCells W V D
  choose Y hs hu hp using at_block A D hL
  let B := C.code.teaching (W := W) C.encode Y
  let P := B.policy
  have hl : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
  have hc (j) : 0 ≤ C.cost j := cell_bound_nonneg (C.nonneg j) hl
  have ht := B.capped (d := fun j =>
    (stageWidth W.stage j:ℝ) * C2.observationRate (Fintype.card ι) W.L) hu
  rw [← Finset.sum_mul,← Nat.cast_sum,stageWidth_sum] at ht
  obtain ⟨hr,hf⟩ := B.performance (fun _ => div_nonneg W.δpos.le (Nat.cast_nonneg _))
    hc (evenly W).le (fun x j => hp _ _ _ _ (C.fits x j))
  have heq (x) : P.encode (W.M.mulVec x) = D.matrix.mulVec x := D.record_factorization x
  let L : P.Linear := {
    index := Rows W V
    S := D.matrix
    legal := D.matrix_legal
    only := fun x y h => (heq x).trans (h.trans (heq y).symm)
    read := id
    values := heq }
  refine ⟨P,⟨hr,rfl,rfl,heq,P.linear_mem hr L,ht⟩,⟨Y,rfl,hs⟩,(worst_le _).mpr ?_⟩
  intro x b
  have hR : 1 ≤ Fintype.card ι := by have := W.large; omega
  rw [← sum_bound W.M W.stage V W.δ hR]
  exact hf x b

end ResidualLesson

end
end PaperMath.Bridge
