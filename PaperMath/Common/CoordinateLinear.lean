module

public import PaperMath.Common.CoordinateRecord

/-! F.50–F.51. Restrict any linear kernel to the known coordinates.
Its image is again a subspace, so the exact cylinder formula applies
without relaxing the competitor class to arbitrary cells. -/
@[expose] public section
namespace PaperMath.CoordinateRecord
noncomputable section
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem projected_lower {V : Submodule (ZMod 2) ((ι ⊕ κ) → ZMod 2)}
    (hv : V ≤ knownCoordinateSpace) :
    (Fintype.card κ : ℝ) + geometricG (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) ≤
      linearObjective V := by
  let p := LinearMap.funLeft (ZMod 2) (ZMod 2) (Sum.inl : ι → ι ⊕ κ)
  let D := (orthogonal V).map p
  have he : (orthogonal V : Set ((ι ⊕ κ) → ZMod 2)) =
      coordinateCylinder (D : Set (ι → ZMod 2)) :=
    saturated_coordinateCylinder (admissible_orthogonal_of_le hv).2
  have hd : (D : Set (ι → ZMod 2)).Nonempty := ⟨0,D.zero_mem⟩
  have hg : geometricG (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) ≤
      cellObjective (D : Set (ι → ZMod 2)) := by
    have h := geometricG_le (show orthogonal D ≤ ⊤ from le_top)
    rw [← cellObjective_orthogonal,orthogonal_orthogonal] at h
    exact h
  rw [← cellObjective_orthogonal,he,cellObjective_coordinateCylinder hd]
  exact add_le_add le_rfl hg

theorem known_linear :
    geometricG (knownCoordinateSpace (ι := ι) (κ := κ)) =
      (Fintype.card κ : ℝ) + geometricG (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) := by
  apply le_antisymm _ (projected_lower (optimalSubspace_spec _).1)
  let U := optimalSubspace (⊤ : Submodule (ZMod 2) (ι → ZMod 2))
  let a : ι ↪ (ι ⊕ κ) := ⟨Sum.inl,Sum.inl_injective⟩
  let e := knownCoordinateSpaceEquiv (ι := ι) (κ := κ)
  have h := coordinateLift_objective_le a e (fun _ _ => rfl) U
  apply (geometricG_le (coordinateLift_le e U)).trans
  simpa [Fintype.card_sum,U,geometricG] using h

omit [Fintype κ] in
theorem appendix_F51 (s : Set ι) :
    geometricG (coordinateSpace s) =
      ((Fintype.card ι - Fintype.card s : ℕ) : ℝ) +
        geometricG (⊤ : Submodule (ZMod 2) (Fin (Fintype.card s) → ZMod 2)) := by
  rw [coordinateSpace_eq_map,geometricG_coordinateEquiv,known_linear,Fintype.card_compl_set]
  have h := geometricG_coordinateEquiv (Fintype.equivFin s)
    (⊤ : Submodule (ZMod 2) (s → ZMod 2))
  rw [Submodule.map_top,LinearEquiv.range] at h
  rw [h]

end
end PaperMath.CoordinateRecord
