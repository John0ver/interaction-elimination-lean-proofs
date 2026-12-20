module

public import PaperMath.Common.GeometricObjectives
public import PaperMath.Appendix.A1Matrix
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
/-- Saturation says exactly that membership is determined by the quotient record. -/
theorem saturated_preimage_image (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    {G : Set (ι → ZMod 2)} (hG : Saturated G (LinearMap.ker Q)) :
    Q ⁻¹' (Q '' G) = G := by
  ext x
  constructor
  · rintro ⟨z, hz, heq⟩
    have hk : x - z ∈ LinearMap.ker Q := by
      change Q (x - z) = 0
      rw [map_sub, heq, sub_self]
    simpa only [add_sub_cancel] using hG z hz (x - z) hk
  · exact fun hx => ⟨x, hx, rfl⟩

/-- Every quotient fiber is a translate of the same kernel, including in restricted cells. -/
def quotientPreimageEquiv (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (hQ : Function.Surjective Q) (D : Set (κ → ZMod 2)) :
    (Q ⁻¹' D) ≃ D × LinearMap.ker Q := by
  let s : (κ → ZMod 2) → (ι → ZMod 2) := fun y => (hQ y).choose
  have hs : ∀ y, Q (s y) = y := fun y => (hQ y).choose_spec
  refine {
    toFun := fun x => ⟨⟨Q x.val, x.property⟩, ⟨x.val - s (Q x.val), ?_⟩⟩
    invFun := fun p => ⟨s p.1.val + p.2.val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change Q (x.val - s (Q x.val)) = 0
    rw [map_sub, hs, sub_self]
  · change Q (s p.1.val + p.2.val) ∈ D
    have hk : Q p.2.val = 0 := p.2.property
    simpa only [map_add, hs, hk, add_zero] using p.1.property
  · intro x
    apply Subtype.ext
    simp only
    abel
  · rintro ⟨y, k⟩
    have hk : Q k.val = 0 := k.property
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add, hs, hk, add_zero]
    · apply Subtype.ext
      simp only [map_add, hs, hk, add_zero]
      abel

/-- The exact quotient-density identity used in D.1. -/
theorem saturated_quotient_card (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (hQ : Function.Surjective Q) {G : Set (ι → ZMod 2)}
    (hG : Saturated G (LinearMap.ker Q)) :
    (Fintype.card (κ → ZMod 2)) * G.toFinset.card =
      (Fintype.card (ι → ZMod 2)) * (Q '' G).toFinset.card := by
  have hrestricted := Fintype.card_congr (quotientPreimageEquiv Q hQ (Q '' G))
  rw [saturated_preimage_image Q hG] at hrestricted
  simp only [Fintype.card_prod, ← Set.toFinset_card] at hrestricted
  have hwhole := Fintype.card_congr (quotientPreimageEquiv Q hQ Set.univ)
  let e : (Q ⁻¹' (Set.univ : Set (κ → ZMod 2))) ≃ (ι → ZMod 2) :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Set.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_setUniv] at hwhole
  rw [hrestricted, hwhole]
  ring

/-- The density ratios agree, with no assumed uniform-fiber premise. -/
theorem saturated_quotient_ratio (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (hQ : Function.Surjective Q) {G : Set (ι → ZMod 2)}
    (hG : Saturated G (LinearMap.ker Q)) (hne : G.Nonempty) :
    (Fintype.card (κ → ZMod 2) : ℝ) / ((Q '' G).toFinset.card : ℝ) =
      (Fintype.card (ι → ZMod 2) : ℝ) / (G.toFinset.card : ℝ) := by
  have hGpos : (0 : ℝ) < G.toFinset.card := by
    exact_mod_cast Set.toFinset_nonempty.mpr hne |>.card_pos
  have hDpos : (0 : ℝ) < (Q '' G).toFinset.card := by
    exact_mod_cast Set.toFinset_nonempty.mpr (hne.image Q) |>.card_pos
  apply (div_eq_div_iff hDpos.ne' hGpos.ne').mpr
  exact_mod_cast saturated_quotient_card Q hQ hG

omit [Fintype ι] [Fintype κ] in
/-- A saturated singleton forces the observation map to be injective. -/
theorem saturated_singleton_injective
    (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (z : ι → ZMod 2)
    (hs : Saturated ({z} : Set (ι → ZMod 2)) (LinearMap.ker Q)) : Function.Injective Q := by
  intro x y hxy
  have hk : x - y ∈ LinearMap.ker Q := by
    change Q (x - y) = 0
    rw [map_sub, hxy, sub_self]
  have hmem := hs z (Set.mem_singleton z) (x - y) hk
  have heq : z + (x - y) = z + 0 := by simpa using Set.mem_singleton_iff.mp hmem
  exact sub_eq_zero.mp (add_left_cancel heq)

end
end PaperMath
