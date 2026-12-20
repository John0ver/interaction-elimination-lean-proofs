module

public import PaperMath.Common.CubeCertificates
public import PaperMath.Common.GeometricBasicBounds

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

omit [Fintype ι] in
theorem saturated_top_eq_univ {C : Set (ι → ZMod 2)} (hne : C.Nonempty)
    (hC : Saturated C ⊤) : C = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨z, hz⟩ := hne
  have h := hC z hz (x - z) (Submodule.mem_top)
  have heq : z + (x - z) = x := by abel
  simpa only [heq] using h

theorem admissible_bot_iff (C : Set (ι → ZMod 2)) :
    AdmissibleCell ⊥ C ↔ C = Set.univ := by
  constructor
  · intro hC
    exact saturated_top_eq_univ hC.1 (by simpa using hC.2)
  · rintro rfl
    exact ⟨Set.univ_nonempty, fun _ _ _ _ => Set.mem_univ _⟩

@[simp] theorem cellDeficit_univ : cellDeficit (Set.univ : Set (ι → ZMod 2)) = 0 := by
  simp [cellDeficit, Real.logb_pow]

@[simp] theorem meanCertificate_univ :
    meanCertificate (Set.univ : Set (ι → ZMod 2)) = (Fintype.card ι : ℝ) := by
  simp [meanCertificate, tau_univ]

/-- With no expert knowledge the full cube is the only admissible cell. -/
@[simp] theorem geometricF_bot :
    geometricF (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = (Fintype.card ι : ℝ) := by
  have h := (admissible_bot_iff _).mp (optimalCell_spec
    (⊥ : Submodule (ZMod 2) (ι → ZMod 2))).1
  simp [geometricF, h, cellObjective]

/-- In one coordinate the upper and lower geometric bounds coincide. -/
theorem geometricF_of_card_one (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : Fintype.card ι = 1) : geometricF W = 1 := by
  apply le_antisymm
  · simpa [hr] using (geometricF_le_geometricG W).trans (geometricG_le_card W)
  · exact one_le_geometricF W (by omega)

theorem geometricG_nonneg (W : Submodule (ZMod 2) (ι → ZMod 2)) : 0 ≤ geometricG W :=
  (geometricF_nonneg W).trans (geometricF_le_geometricG W)

/-- The dimension-zero convention used by the lifting lemma follows from the definition. -/
theorem geometricG_of_card_zero (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : Fintype.card ι = 0) : geometricG W = 0 := by
  apply le_antisymm
  · simpa [hr] using geometricG_le_card W
  · exact geometricG_nonneg W

end
end PaperMath
