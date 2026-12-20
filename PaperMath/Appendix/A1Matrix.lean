module

public import PaperMath.Common.Orthogonality
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace PaperMath

variable {K ι ρ : Type*} [Field K] [Fintype ι] [Fintype ρ] {m : ℕ}

def rowSpace (A : Matrix ρ ι K) : Submodule K (ι → K) :=
  Submodule.span K (Set.range A.row)

omit [Fintype ρ] in
/-- Standard binary dot orthogonality to the row space is exactly matrix kernel
membership. The statement is valid over any field. -/
theorem orthogonal_rowSpace (A : Matrix ρ ι K) :
    orthogonal (rowSpace A) = LinearMap.ker A.mulVecLin := by
  ext x
  constructor
  · intro hx
    change A.mulVec x = 0
    funext i
    exact hx (A.row i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hx v hv
    change A.mulVec x = 0 at hx
    change dotProduct v x = 0
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact congrFun hx i
    | zero => simp
    | add a b ha hb iha ihb =>
      rw [add_dotProduct, iha, ihb, add_zero]
    | smul c a ha ih =>
      rw [smul_dotProduct, ih, smul_zero]

/-- The matrix statement of equation (A.1). -/
theorem A1_dimension_sum (A : Matrix ρ ι K) (stage : ι → Fin m) :
    (∑ j ∈ Finset.range m,
      Module.finrank K (stageKnowledge (rowSpace A) stage j)) = A.rank := by
  rw [stageKnowledge_finrank_sum, Matrix.rank_eq_finrank_span_row]
  rfl

omit [Fintype ρ] in
/-- The matrix statement of equation (A.2). -/
theorem A1_kernel_projection (A : Matrix ρ ι K) (stage : ι → Fin m) (j : ℕ) :
    orthogonal (stageKnowledge (rowSpace A) stage j) =
      (LinearMap.ker A.mulVecLin ⊓ suffixSupport stage j).map
        (currentRestriction stage j) := by
  rw [stageKnowledge_orthogonal, orthogonal_rowSpace]

end PaperMath
