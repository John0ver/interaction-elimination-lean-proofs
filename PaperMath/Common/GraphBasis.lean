module

public import PaperMath.Common.GraphGeometry

/-! L.17–L.18. Select the record basis from the actual incidence rows. Boundary checks are obtained by a public matrix applied to the selected record. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


structure RowBasis (D : Mat n r) where
  rows : ℕ
  Q : Mat rows r
  independent : LinearIndependent (ZMod 2) Q.row
  span : rowSpace Q = rowSpace D
  selected : ∃ f : Fin rows → Fin n, Function.Injective f ∧ Q = D.submatrix f id

theorem row_basis (D : Mat n r) : Nonempty (RowBasis D) := by
  obtain ⟨κ,f,hf,hs,hi⟩ := exists_linearIndependent' (ZMod 2) D.row
  let : Fintype κ := Fintype.ofInjective f hf
  let e := (Fintype.equivFin κ).symm
  let Q : Mat (Fintype.card κ) r := D.submatrix (f ∘ e) id
  refine ⟨⟨_,Q,hi.comp e e.injective,?_,f ∘ e,hf.comp e.injective,rfl⟩⟩
  change Submodule.span (ZMod 2) (Set.range ((D.row ∘ f) ∘ e)) = _
  rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,hs]
  rfl

variable {g : ℕ}

theorem RowBasis.size (B : RowBasis D) : B.rows = D.rank := by
  rw [D.rank_eq_finrank_span_row,show Submodule.span (ZMod 2) (Set.range D.row) =
    rowSpace B.Q from B.span.symm]
  change B.rows = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B.Q.row))
  rw [← B.Q.rank_eq_finrank_span_row,B.independent.rank_matrix,Fintype.card_fin]

theorem RowBasis.hidden (B : RowBasis D) (hn : NoBridge D) : NoBridge B.Q := by
  intro e
  obtain ⟨x,hx,h⟩ := hn e
  exact ⟨x,kernel_of_rows B.span.le x hx,h⟩

theorem RowBasis.mass_eq (B : RowBasis D) : mass B.Q = mass D := by
  rw [← row_mass,← row_mass,B.span]

theorem RowBasis.factor (B : RowBasis D) (P : Boundary D g) :
    ∃ C : Mat P.bits B.rows, P.H = C * B.Q := by
  obtain ⟨E,hE⟩ := RankLesson.convert_rows B.Q P.H (P.legal.trans B.span.ge)
  refine ⟨LinearMap.toMatrix' E,Matrix.mulVec_injective ?_⟩
  funext x
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,hE]

theorem HighGirth.basis_rank (h : HighGirth D g) (B : RowBasis D) :
    r ≤ 8*B.rows ∧ 5*B.rows ≤ 2*r := by
  rw [B.size]
  exact ⟨h.rank_nullity.1,h.rank_nullity.2.1⟩

end
end PaperMath.Graph
