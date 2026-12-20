module

public import PaperMath.Common.CoordinateLinear

/-! Reduction to a single block, including invariance of the full
kernel cost under the canonical coordinate reindexing. -/
@[expose] public section
namespace PaperMath.OneBlock
noncomputable section
open FixedLesson LinearStageExecution
open scoped Classical
variable {ι ρ : Type*} [Fintype ι]
variable (M : Matrix ρ ι (ZMod 2)) (s : ι → Fin 1)

abbrev Pos (s : ι → Fin 1) (j : Fin 1) := {i // (s i).val = j.val}

def loc (j : Fin 1) : ι ≃ Pos s j where
  toFun i := ⟨i,congrArg Fin.val (Subsingleton.elim (s i) j)⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem width (j : Fin 1) : stageWidth s j = Fintype.card ι :=
  (Fintype.card_congr (loc s j)).symm

omit [Fintype ι] in
theorem identify (j : Fin 1) :
    space M s j = (rowSpace M).map (coordinateEquiv (loc s j)).toLinearMap := by
  have h : prefixKnowledge (rowSpace M) s (j.val+1) = rowSpace M := by
    rw [show j.val + 1 = 1 by omega]
    exact prefixKnowledge_end _ s
  unfold space stageKnowledge
  rw [h]
  rfl

theorem stage_rank [Fintype ρ] (j : Fin 1) :
    Module.finrank (ZMod 2) (space M s j) = M.rank := by
  rw [identify,finrank_coordinateEquiv]
  exact M.rank_eq_finrank_span_row.symm

theorem phi : workflowPhi M s = geometricF (rowSpace M) := by
  change (∑ j, geometricF (space M s j)) = _
  simp only [Finset.univ_unique,Finset.sum_singleton,identify,geometricF_coordinateEquiv]

theorem psi : workflowG M s = geometricG (rowSpace M) := by
  change (∑ j, geometricG (space M s j)) = _
  simp only [Finset.univ_unique,Finset.sum_singleton,identify,geometricG_coordinateEquiv]

theorem tker : workflowTker M s = tau 0 (orthogonal (rowSpace M) : Set (ι → ZMod 2)) := by
  change (∑ j, tau 0 (orthogonal (space M s j) : Set (Pos s j → ZMod 2))) = _
  rw [Finset.univ_unique,Finset.sum_singleton,identify,orthogonal_coordinateEquiv]
  have h := tau_coordinateEquiv (loc s default) 0
    (orthogonal (rowSpace M) : Set (ι → ZMod 2))
  rw [map_zero] at h
  exact h

theorem acq : RankSums.P (stageWidth s) =
    (Fintype.card ι:ℝ) * Real.log ((Fintype.card ι:ℝ)+1) := by
  simp [RankSums.P,width]

end
end PaperMath.OneBlock
