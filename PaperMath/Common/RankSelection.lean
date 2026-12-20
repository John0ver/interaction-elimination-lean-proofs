module

public import PaperMath.Appendix.J4

/-! J.44. The label is an actual submatrix with rank many rows, including rank zero. -/
@[expose] public section
namespace PaperMath.RankLesson
noncomputable section
open scoped Classical
variable {ι ρ : Type*} [Fintype ι]

/-- Select an independent subset of the given rows. The encoding
is the restriction of the record itself, even for records outside the range. -/
theorem select_rows [Finite ρ] (M : Matrix ρ ι (ZMod 2)) :
    ∃ (j : Fin M.rank ↪ ρ) (L : Label M),
      L.Q = M.submatrix j id ∧ L.Q.rank = M.rank ∧
      (∀ r, L.encode r = r ∘ j) ∧
      (∀ x, M.mulVec x = L.D.mulVec (L.Q.mulVec x)) ∧
      (∀ x y, L.Q.mulVec x = L.Q.mulVec y ↔ M.mulVec x = M.mulVec y) := by
  obtain ⟨κ,g,hg,hs,hi⟩ := exists_linearIndependent' (ZMod 2) M.row
  let : Finite κ := Finite.of_injective g hg
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row,← hs,finrank_span_eq_card hi]
  let e : Fin M.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let j : Fin M.rank ↪ ρ := ⟨g ∘ e,hg.comp e.injective⟩
  let Q := M.submatrix j id
  have hr : Q.row = (M.row ∘ g) ∘ e := rfl
  have hi' : LinearIndependent (ZMod 2) Q.row := hr.symm ▸ (hi.comp e e.injective)
  have hs' : rowSpace Q = rowSpace M := by
    unfold rowSpace
    rw [hr,Set.range_comp (M.row ∘ g),e.surjective.range_eq,Set.image_univ,hs]
  let E : (ρ → ZMod 2) →ₗ[ZMod 2] (Fin M.rank → ZMod 2) :=
    LinearMap.pi (fun i => LinearMap.proj (j i))
  have he : ∀ x, E (M.mulVec x) = Q.mulVec x := by intro x; rfl
  obtain ⟨B,hB⟩ := convert_rows Q M hs'.ge
  let D := LinearMap.toMatrix' B
  have hD : M = D * Q := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec]
    exact (LinearMap.toMatrix'_mulVec B (Q.mulVec x) |>.trans (hB x)).symm
  have hk : Q.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card hi',Fintype.card_fin]
  have hq (x) : M.mulVec x = D.mulVec (Q.mulVec x) := by rw [Matrix.mulVec_mulVec,← hD]
  refine ⟨j,⟨Q,hi',hs',E,D,he,hD⟩,rfl,hk,fun _ => rfl,hq,?_⟩
  intro x y
  change Q.mulVec x = Q.mulVec y ↔ M.mulVec x = M.mulVec y
  exact ⟨fun h => (hq x).trans ((congrArg D.mulVec h).trans (hq y).symm),
    fun h => (he x).symm.trans ((congrArg E h).trans (he y))⟩

end
end PaperMath.RankLesson
