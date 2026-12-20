module

public import PaperMath.Common.GeometricBasicBounds

/-! Coordinate bijections preserve the paper's certificate and geometric values. -/

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

variable {K ι κ : Type*} [Field K]

/-- Relabel coordinates by a bijection, with the target coordinate pulled back. -/
def coordinateEquiv (e : ι ≃ κ) : (ι → K) ≃ₗ[K] (κ → K) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv := by intro x; funext i; simp
  right_inv := by intro y; funext j; simp

@[simp] theorem coordinateEquiv_apply (e : ι ≃ κ) (x : ι → K) (j : κ) :
    coordinateEquiv e x j = x (e.symm j) := rfl

@[simp] theorem coordinateEquiv_symm_apply (e : ι ≃ κ) (x : ι → K) :
    coordinateEquiv e.symm (coordinateEquiv e x) = x := by
  funext i
  simp

@[simp] theorem coordinateEquiv_apply_symm (e : ι ≃ κ) (x : κ → K) :
    coordinateEquiv e (coordinateEquiv e.symm x) = x := by
  funext i
  simp

@[simp] theorem coordinateEquiv_image_symm (e : ι ≃ κ) (C : Set (ι → K)) :
    coordinateEquiv e.symm '' (coordinateEquiv e '' C) = C := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa only [coordinateEquiv_symm_apply] using hx
  · intro hz
    exact ⟨coordinateEquiv e z, ⟨z, hz, rfl⟩, coordinateEquiv_symm_apply e z⟩

@[simp] theorem coordinateEquiv_map_symm (e : ι ≃ κ) (W : Submodule K (ι → K)) :
    (W.map (coordinateEquiv e).toLinearMap).map (coordinateEquiv e.symm).toLinearMap = W := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change coordinateEquiv e.symm (coordinateEquiv e x) ∈ W
    rw [coordinateEquiv_symm_apply]
    exact hx
  · intro hz
    exact ⟨coordinateEquiv e z, ⟨z, hz, rfl⟩, coordinateEquiv_symm_apply e z⟩

variable [Fintype ι] [Fintype κ]

theorem dotProduct_coordinateEquiv (e : ι ≃ κ) (x y : ι → K) :
    dotProduct (coordinateEquiv e x) (coordinateEquiv e y) = dotProduct x y := by
  exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)

theorem orthogonal_coordinateEquiv (e : ι ≃ κ) (W : Submodule K (ι → K)) :
    orthogonal (W.map (coordinateEquiv e).toLinearMap) =
      (orthogonal W).map (coordinateEquiv e).toLinearMap := by
  ext x
  constructor
  · intro hx
    refine ⟨coordinateEquiv e.symm x, ?_, coordinateEquiv_apply_symm e x⟩
    intro v hv
    have h := hx (coordinateEquiv e v) ⟨v, hv, rfl⟩
    change dotProduct (coordinateEquiv e v) x = 0 at h
    change dotProduct v (coordinateEquiv e.symm x) = 0
    rw [← dotProduct_coordinateEquiv e v (coordinateEquiv e.symm x), coordinateEquiv_apply_symm]
    exact h
  · rintro ⟨v, hv, rfl⟩ u ⟨w, hw, rfl⟩
    change dotProduct (coordinateEquiv e w) (coordinateEquiv e v) = 0
    rw [dotProduct_coordinateEquiv]
    exact hv w hw

theorem certificateMass_coordinateEquiv (e : ι ≃ κ) (a : ι → ℝ) :
    certificateMass (coordinateEquiv e a) = certificateMass a := by
  exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)

theorem differing_mass_coordinateEquiv (e : ι ≃ κ)
    (z y : ι → ZMod 2) (a : ι → ℝ) :
    (∑ j ∈ differingCoordinates (coordinateEquiv e z) (coordinateEquiv e y),
      coordinateEquiv e a j) = ∑ i ∈ differingCoordinates z y, a i := by
  classical
  apply Finset.sum_equiv e.symm
  · intro j
    constructor
    · intro hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j hj
    rfl

theorem certificate_coordinateEquiv (e : ι ≃ κ) {z : ι → ZMod 2}
    {C : Set (ι → ZMod 2)} {a : ι → ℝ} (ha : IsCertificate z C a) :
    IsCertificate (coordinateEquiv e z) (coordinateEquiv e '' C) (coordinateEquiv e a) := by
  refine ⟨fun j => ha.1 (e.symm j), ?_⟩
  rintro y ⟨x, hx, rfl⟩ hne
  rw [differing_mass_coordinateEquiv]
  exact ha.2 x hx (fun h => hne (congrArg (coordinateEquiv e) h))

theorem tau_coordinateEquiv_le (e : ι ≃ κ) (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    tau (coordinateEquiv e z) (coordinateEquiv e '' C) ≤ tau z C := by
  have h := tau_le_certificate (certificate_coordinateEquiv e (optimalCertificate_spec z C).1)
  simpa only [certificateMass_coordinateEquiv, tau] using h

theorem tau_coordinateEquiv (e : ι ≃ κ) (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    tau (coordinateEquiv e z) (coordinateEquiv e '' C) = tau z C := by
  apply le_antisymm (tau_coordinateEquiv_le e z C)
  simpa only [coordinateEquiv_symm_apply, coordinateEquiv_image_symm] using
    tau_coordinateEquiv_le e.symm (coordinateEquiv e z) (coordinateEquiv e '' C)

omit [Fintype ι] in
theorem toFinset_coordinateEquiv_image (e : ι ≃ κ) (C : Set (ι → ZMod 2))
    [Fintype C] [Fintype (coordinateEquiv e '' C)] :
    (coordinateEquiv e '' C).toFinset = C.toFinset.image (coordinateEquiv e) := by
  classical
  ext x
  simp only [Set.mem_toFinset, Finset.mem_image, Set.mem_image]

omit [Fintype ι] in
theorem card_coordinateEquiv_image (e : ι ≃ κ) (C : Set (ι → ZMod 2))
    [Fintype C] [Fintype (coordinateEquiv e '' C)] :
    (coordinateEquiv e '' C).toFinset.card = C.toFinset.card := by
  classical
  rw [toFinset_coordinateEquiv_image, Finset.card_image_of_injective _ (coordinateEquiv e).injective]

theorem cellDeficit_coordinateEquiv (e : ι ≃ κ) (C : Set (ι → ZMod 2)) :
    cellDeficit (coordinateEquiv e '' C) = cellDeficit C := by
  classical
  unfold cellDeficit
  rw [card_coordinateEquiv_image, Fintype.card_congr e]

theorem meanCertificate_coordinateEquiv (e : ι ≃ κ) (C : Set (ι → ZMod 2)) :
    meanCertificate (coordinateEquiv e '' C) = meanCertificate C := by
  classical
  unfold meanCertificate
  rw [card_coordinateEquiv_image, toFinset_coordinateEquiv_image, Finset.sum_image]
  · simp only [tau_coordinateEquiv]
  · exact fun _ _ _ _ h => (coordinateEquiv e).injective h

theorem cellObjective_coordinateEquiv (e : ι ≃ κ) (C : Set (ι → ZMod 2)) :
    cellObjective (coordinateEquiv e '' C) = cellObjective C := by
  rw [cellObjective, cellObjective, cellDeficit_coordinateEquiv, meanCertificate_coordinateEquiv]

theorem admissible_coordinateEquiv (e : ι ≃ κ)
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {C : Set (ι → ZMod 2)}
    (hC : AdmissibleCell W C) :
    AdmissibleCell (W.map (coordinateEquiv e).toLinearMap) (coordinateEquiv e '' C) := by
  refine ⟨hC.1.image _, ?_⟩
  rw [orthogonal_coordinateEquiv]
  rintro x ⟨y, hy, rfl⟩ v ⟨u, hu, rfl⟩
  exact ⟨y + u, hC.2 y hy u hu, (coordinateEquiv e).map_add y u⟩

theorem geometricF_coordinateEquiv_le (e : ι ≃ κ)
    (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricF (W.map (coordinateEquiv e).toLinearMap) ≤ geometricF W := by
  have h := geometricF_le (admissible_coordinateEquiv e (optimalCell_spec W).1)
  simpa only [cellObjective_coordinateEquiv, geometricF] using h

theorem geometricF_coordinateEquiv (e : ι ≃ κ)
    (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricF (W.map (coordinateEquiv e).toLinearMap) = geometricF W := by
  apply le_antisymm (geometricF_coordinateEquiv_le e W)
  simpa only [coordinateEquiv_map_symm] using
    geometricF_coordinateEquiv_le e.symm (W.map (coordinateEquiv e).toLinearMap)

omit [Fintype ι] [Fintype κ] in
theorem finrank_coordinateEquiv (e : ι ≃ κ) (W : Submodule K (ι → K)) :
    Module.finrank K (W.map (coordinateEquiv e).toLinearMap) = Module.finrank K W :=
  (Submodule.equivMapOfInjective (coordinateEquiv e).toLinearMap
    (coordinateEquiv e).injective W).finrank_eq.symm

theorem linearObjective_coordinateEquiv (e : ι ≃ κ)
    (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    linearObjective (W.map (coordinateEquiv e).toLinearMap) = linearObjective W := by
  unfold linearObjective
  rw [finrank_coordinateEquiv, orthogonal_coordinateEquiv]
  congr 1
  change tau 0 (coordinateEquiv e '' (orthogonal W : Set (ι → ZMod 2))) =
    tau 0 (orthogonal W : Set (ι → ZMod 2))
  simpa only [map_zero] using tau_coordinateEquiv e 0 (orthogonal W : Set (ι → ZMod 2))

theorem geometricG_coordinateEquiv_le (e : ι ≃ κ)
    (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricG (W.map (coordinateEquiv e).toLinearMap) ≤ geometricG W := by
  have h := geometricG_le (Submodule.map_mono (f := (coordinateEquiv e).toLinearMap)
    (optimalSubspace_spec W).1)
  simpa only [linearObjective_coordinateEquiv, geometricG] using h

theorem geometricG_coordinateEquiv (e : ι ≃ κ)
    (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricG (W.map (coordinateEquiv e).toLinearMap) = geometricG W := by
  apply le_antisymm (geometricG_coordinateEquiv_le e W)
  simpa only [coordinateEquiv_map_symm] using
    geometricG_coordinateEquiv_le e.symm (W.map (coordinateEquiv e).toLinearMap)

end
end PaperMath
