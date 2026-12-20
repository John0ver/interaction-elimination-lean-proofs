module

public import PaperMath.Common.LinearStageLessons
public import PaperMath.Common.RankLesson

/-! F.2 and N.3. The lifted basis has the full original row space. Removing its past coefficients preserves exactly each current-stage space, including zero-dimensional stages. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open LinearStageLessons
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

variable (A : Matrix ρ ι (ZMod 2)) (s : ι → Fin m)

abbrev stages (j : Fin m) := stageKnowledge (rowSpace A) s j.val

def basis : Data A s (stages A s) :=
  Classical.choice (exists_data A s (stages A s) (fun _ => le_rfl))

abbrev stacked := (basis A s).matrix

theorem stage_sum [Fintype ρ] :
    (∑ j : Fin m, Module.finrank (ZMod 2) (stages A s j)) = A.rank := by
  rw [← A1_dimension_sum A s]
  exact Fin.sum_univ_eq_sum_range (fun j => Module.finrank (ZMod 2)
    (stageKnowledge (rowSpace A) s j)) m

theorem full [Fintype ρ] : rowSpace (stacked A s) = rowSpace A := by
  apply Submodule.eq_of_le_of_finrank_le (basis A s).matrix_legal
  have h : (stacked A s).rank = A.rank :=
    (basis A s).matrix_rank.trans (stage_sum A s)
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row] at h
  exact h.ge

theorem same_information [Fintype ρ] :
    (∃ f : (ρ → ZMod 2) →ₗ[ZMod 2] (Data.Rows (V := stages A s) → ZMod 2),
      ∀ x, f (A.mulVec x) = (stacked A s).mulVec x) ∧
    (∃ g : (Data.Rows (V := stages A s) → ZMod 2) →ₗ[ZMod 2] (ρ → ZMod 2),
      ∀ x, g ((stacked A s).mulVec x) = A.mulVec x) :=
  ⟨⟨(basis A s).recordMap,(basis A s).record_factorization⟩,
    RankLesson.convert_rows _ _ (full A s).ge⟩

def diagonal : Matrix (Data.Rows (V := stages A s)) ι (ZMod 2) :=
  fun u i => if (s i).val = u.1.val then (basis A s).lifted u.1 u.2 i else 0

theorem diag_support (j : Fin m) (k : Fin (Module.finrank (ZMod 2) (stages A s j))) :
    (diagonal A s).row ⟨j,k⟩ ∈ prefixSupport s (j.val+1) := by
  intro i hi
  change (if (s i).val = j.val then _ else (0 : ZMod 2)) = 0
  exact ite_eq_right (by omega)

theorem diag_restrict (j : Fin m) (k : Fin (Module.finrank (ZMod 2) (stages A s j))) :
    currentRestriction s j.val ((diagonal A s).row ⟨j,k⟩) =
      currentRestriction s j.val ((basis A s).lifted j k) := by
  funext i
  change (if (s i.val).val = j.val then _ else (0 : ZMod 2)) = _
  exact ite_eq_left i.property

theorem diag_independent : LinearIndependent (ZMod 2) (diagonal A s).row := by
  apply lifted_rows_independent s _ (diag_support A s)
  intro j
  simp_rw [diag_restrict]
  exact (basis A s).independent j

theorem diag_rank :
    (diagonal A s).rank = ∑ j, Module.finrank (ZMod 2) (stages A s j) := by
  rw [(diag_independent A s).rank_matrix]
  simp [Data.Rows,Fintype.card_sigma]

theorem diag_le (j : Fin m) : stages A s j ≤ stages (diagonal A s) s j := by
  have he : rowSpace ((basis A s).currentMatrix j) = stages A s j := (basis A s).span_eq j
  rw [← he]
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨_,⟨Submodule.subset_span ⟨⟨j,k⟩,rfl⟩,diag_support A s j k⟩,diag_restrict A s j k⟩

theorem diag_eq (j : Fin m) : stages (diagonal A s) s j = stages A s j := by
  have he := (diag_rank A s).symm.trans (stage_sum (diagonal A s) s).symm
  have hf := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => Submodule.finrank_mono (diag_le A s i))).mp he j (Finset.mem_univ j)
  exact (Submodule.eq_of_le_of_finrank_le (diag_le A s j) hf.ge).symm

theorem stage_equivalence [Fintype ρ] (j : Fin m) :
    stages A s j = stages (stacked A s) s j ∧
    stages (stacked A s) s j = rowSpace ((basis A s).currentMatrix j) ∧
    rowSpace ((basis A s).currentMatrix j) = stages (diagonal A s) s j := by
  have hs : stages (stacked A s) s j = stages A s j := by unfold stages; rw [full]
  have hh : rowSpace ((basis A s).currentMatrix j) = stages A s j := (basis A s).span_eq j
  exact ⟨hs.symm,hs.trans hh.symm,hh.trans (diag_eq A s j).symm⟩

end
end PaperMath.Design
