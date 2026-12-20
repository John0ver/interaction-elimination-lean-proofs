module

public import PaperMath.Common.TranslateCover
public import PaperMath.Common.SaturatedQuotient
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

variable {H : Type*} [AddCommGroup H] {M : ℕ}

/-- The first public translate containing the record; its only varying input is that record. -/
def firstCoverIndex (D : Finset H) (v : Fin M → H)
    (hcover : ∀ t : H, ∃ i : Fin M, t - v i ∈ D) (t : H) : Fin M :=
  (Finset.univ.filter (fun i => t - v i ∈ D)).min' (by
    obtain ⟨i, hi⟩ := hcover t
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

theorem firstCoverIndex_mem (D : Finset H) (v : Fin M → H)
    (hcover : ∀ t : H, ∃ i : Fin M, t - v i ∈ D) (t : H) :
    t - v (firstCoverIndex D v hcover t) ∈ D := by
  have hmem : firstCoverIndex D v hcover t ∈
      Finset.univ.filter (fun i : Fin M => t - v i ∈ D) := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

theorem firstCoverIndex_min (D : Finset H) (v : Fin M → H)
    (hcover : ∀ t : H, ∃ i : Fin M, t - v i ∈ D) (t : H)
    (i : Fin M) (hi : t - v i ∈ D) : firstCoverIndex D v hcover t ≤ i := by
  exact (Finset.univ.filter (fun j : Fin M => t - v j ∈ D)).min'_le i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- The index fibers are precisely the first-cover cells, including overlaps removed earlier. -/
theorem firstCoverIndex_eq_iff (D : Finset H) (v : Fin M → H)
    (hcover : ∀ t : H, ∃ i : Fin M, t - v i ∈ D) (t : H) (i : Fin M) :
    firstCoverIndex D v hcover t = i ↔
      t - v i ∈ D ∧ ∀ j : Fin M, j < i → t - v j ∉ D := by
  constructor
  · intro hi
    refine ⟨hi ▸ firstCoverIndex_mem D v hcover t, ?_⟩
    intro j hj hmem
    have hle := firstCoverIndex_min D v hcover t j hmem
    rw [hi] at hle
    exact (not_lt_of_ge hle) hj
  · rintro ⟨hi, hfirst⟩
    apply le_antisymm (firstCoverIndex_min D v hcover t i hi)
    by_contra hle
    exact hfirst _ (lt_of_not_ge hle) (firstCoverIndex_mem D v hcover t)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A record fiber after the offset becomes known. Its only inputs are the public
encoder, the transmitted label, and the offset, not the unknown true word. -/
def offsetDecodedCell (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    {Label : Type*} (encode : (κ → ZMod 2) → Label) (label : Label) (d : κ → ZMod 2) :
    Set (ι → ZMod 2) := {x | encode (Q x + d) = label}

omit [Fintype ι] [Fintype κ] in
theorem offsetDecodedCell_contains (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    {Label : Type*} (encode : (κ → ZMod 2) → Label) (x : ι → ZMod 2) (d : κ → ZMod 2) :
    x ∈ offsetDecodedCell Q encode (encode (Q x + d)) d := rfl

omit [Fintype ι] [Fintype κ] in
/-- The decoder is exactly the shifted first-cover fiber written in the paper. -/
theorem offsetDecodedCell_eq_preimage (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    {Label : Type*} (encode : (κ → ZMod 2) → Label) (label : Label) (d : κ → ZMod 2) :
    offsetDecodedCell Q encode label d =
      Q ⁻¹' ((fun t => t + d) '' {t | encode t = label}) := by
  ext x
  constructor
  · intro hx
    refine ⟨Q x + d, hx, ?_⟩
    change (Q x + d) + d = Q x
    rw [add_assoc, ZModModule.add_self, add_zero]
  · rintro ⟨t, ht, heq⟩
    change encode (Q x + d) = label
    rw [← heq, add_assoc, ZModModule.add_self, add_zero]
    exact ht

omit [Fintype ι] [Fintype κ] in
theorem offsetDecodedCell_embedding (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    {Label Bits : Type*} (encode : (κ → ZMod 2) → Label) (e : Label ↪ Bits)
    (label : Label) (d : κ → ZMod 2) :
    offsetDecodedCell Q (e ∘ encode) (e label) d = offsetDecodedCell Q encode label d := by
  ext x
  exact e.injective.eq_iff

/-- Every decoded root inherits a certificate from a translate of the good-root cell. -/
theorem offsetDecodedCell_certificate
    (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (hQ : Function.Surjective Q)
    {G : Set (ι → ZMod 2)} (hG : Saturated G (LinearMap.ker Q))
    {B : ℝ} (hB : ∀ z ∈ G, tau z G ≤ B) (v : Fin M → (κ → ZMod 2))
    (hcover : ∀ t : κ → ZMod 2, ∃ i : Fin M, t - v i ∈ (Q '' G).toFinset)
    (label : Fin M) (d : κ → ZMod 2) (z : ι → ZMod 2)
    (hz : z ∈ offsetDecodedCell Q (firstCoverIndex (Q '' G).toFinset v hcover) label d) :
    tau z (offsetDecodedCell Q (firstCoverIndex (Q '' G).toFinset v hcover) label d) ≤ B := by
  obtain ⟨z₀, hz₀⟩ := hQ (v label - d)
  have hroot {x : ι → ZMod 2}
      (hx : x ∈ offsetDecodedCell Q (firstCoverIndex (Q '' G).toFinset v hcover) label d) :
      x - z₀ ∈ G := by
    have hmem := firstCoverIndex_mem (Q '' G).toFinset v hcover (Q x + d)
    change firstCoverIndex (Q '' G).toFinset v hcover (Q x + d) = label at hx
    rw [hx] at hmem
    have hq : Q (x - z₀) = Q x + d - v label := by
      rw [map_sub, hz₀]
      abel
    have hpre : x - z₀ ∈ Q ⁻¹' (Q '' G) := by
      change Q (x - z₀) ∈ Q '' G
      rw [hq]
      exact Set.mem_toFinset.mp hmem
    rwa [saturated_preimage_image Q hG] at hpre
  have hsub : offsetDecodedCell Q (firstCoverIndex (Q '' G).toFinset v hcover) label d ⊆
      (fun x => x + z₀) '' G := by
    intro x hx
    exact ⟨x - z₀, hroot hx, sub_add_cancel x z₀⟩
  calc
    _ ≤ tau z ((fun x => x + z₀) '' G) := tau_mono hsub
    _ = tau (z - z₀) G := by simpa only [sub_add_cancel] using tau_translate (z - z₀) z₀ G
    _ ≤ B := hB _ (hroot hz)

end
end PaperMath
