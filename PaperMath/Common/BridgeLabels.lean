module

public import PaperMath.Common.BridgeCells

/-! Any family of stage subspaces yields a genuine fixed-linear initial protocol. The expert sends the lifted labels, and the agent alone subtracts the earlier coordinates. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees LinearStageExecution
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

variable (W : Workflow ι ρ m) (V : Spaces W.stage)

abbrev Rows (W : Workflow ι ρ m) (V : Spaces W.stage) :=
  Σ j : Fin m, Fin (Module.finrank (ZMod 2) (V j))

def linearCells (D : LinearStageLessons.Data W.M W.stage V) :
    Cells W (Rows W V → ZMod 2) where
  width := ∑ j, Module.finrank (ZMod 2) (V j)
  code := Codec.pack (by simp [Rows,ZMod.card,Fintype.card_sigma])
  encode := D.recordMap
  cell t j y := D.cell j (fun k => t ⟨j,k⟩) y
  mass j := stageTau W.M W.stage j V
  nonneg j := tau_nonneg _ _
  fits x j := by
    rw [D.record_factorization]
    exact D.correct_prefix_contains j x _ (GeometricStageExecution.prefix_correct W.stage x j.val)
  cert t j y _ hz := (D.cell_tau j (fun k => t ⟨j,k⟩) y hz).le

theorem linear_witness (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hV : ∀ j, V j ≤ stageKnowledge (rowSpace W.M) W.stage j.val) :
    ∃ f ∈ (classes W).linear, ∀ x b, f x b ≤
      W.γ * ((∑ j, Module.finrank (ZMod 2) (V j) : ℕ):ℝ) +
      W.w * ∑ j, Bound W.M W.stage W.δ j V := by
  obtain ⟨D⟩ := LinearStageLessons.exists_data W.M W.stage V hV
  obtain ⟨P,_,he,hr,hf⟩ := (linearCells W V D).realize hL
  have heq (x) : P.encode (W.M.mulVec x) = D.matrix.mulVec x := by
    rw [he]; exact D.record_factorization x
  let L : P.Linear := {
    index := Rows W V
    S := D.matrix
    legal := D.matrix_legal
    only := fun x y h => (heq x).trans (h.trans (heq y).symm)
    read := id
    values := heq }
  exact ⟨P.fees,P.linear_mem hr L,hf⟩

end
end PaperMath.Bridge
