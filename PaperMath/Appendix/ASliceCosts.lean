module

public import PaperMath.Common.CoordinateSlicing

/-! A.22 with the conditional entropy and restricted mass of the same root certificates. -/
@[expose] public section
namespace PaperMath.CellProof
noncomputable section
open scoped Classical


variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local instance : DecidableEq (ι ⊕ κ) := Classical.decEq _

/-- Conditional entropy in bits of X_I given X_J, for X uniform on C. -/
def conditionalBits (C : Set ((ι ⊕ κ) → ZMod 2)) : ℝ :=
  ∑ y, sliceProbability C y * Real.logb 2 ((coordinateSlice C y).toFinset.card : ℝ)

/-- Average weight on I of certificates chosen on the full cell. -/
def restrictedMass (C : Set ((ι ⊕ κ) → ZMod 2))
    (a : ((ι ⊕ κ) → ZMod 2) → (ι ⊕ κ) → ℝ) : ℝ :=
  (∑ z ∈ C.toFinset, certificateMass (a z ∘ Sum.inl)) / (C.toFinset.card:ℝ)

theorem entropy_identity (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty) :
    (∑ y, sliceProbability C y * cellDeficit (coordinateSlice C y)) =
      (Fintype.card ι:ℝ) - conditionalBits C := by
  simp only [cellDeficit,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    sum_sliceProbability C hC,one_mul,conditionalBits]

theorem mass_sandwich (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty)
    (a : ((ι ⊕ κ) → ZMod 2) → (ι ⊕ κ) → ℝ)
    (ha : ∀ z ∈ C, IsCertificate z C (a z) ∧ certificateMass (a z) = tau z C) :
    (∑ y, sliceProbability C y * meanCertificate (coordinateSlice C y)) ≤
      restrictedMass C a ∧ restrictedMass C a ≤ meanCertificate C := by
  constructor
  · simp_rw [sliceProbability_mul_meanCertificate C hC]
    rw [← Finset.sum_div,restrictedMass,
      ← sum_coordinateSlices C (fun z => certificateMass (a z ∘ Sum.inl))]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro x hx
    have hm : x ∈ coordinateSlice C y := Set.mem_toFinset.mp hx
    exact tau_le_certificate (coordinateSlice_certificate (ha (Sum.elim x y) hm).1)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨h,hopt⟩ := ha z (Set.mem_toFinset.mp hz)
    rw [← hopt,certificateMass_sum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h.1 (Sum.inr i))

/-- The two inequalities in A.22 with the sum over the selected optimal
certificates of C restricted to I. -/
theorem appendix_A22 (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty)
    (a : ((ι ⊕ κ) → ZMod 2) → (ι ⊕ κ) → ℝ)
    (ha : ∀ z ∈ C, IsCertificate z C (a z) ∧ certificateMass (a z) = tau z C) :
    geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) ≤
      (Fintype.card ι:ℝ) - conditionalBits C + restrictedMass C a ∧
    (Fintype.card ι:ℝ) - conditionalBits C + restrictedMass C a ≤
      (Fintype.card (ι ⊕ κ):ℝ) - Real.logb 2 (C.toFinset.card:ℝ) + meanCertificate C := by
  obtain ⟨hl,hu⟩ := mass_sandwich C hC a ha
  rw [← entropy_identity C hC]
  refine ⟨?_,add_le_add (sum_sliceProbability_mul_cellDeficit_le C hC) hu⟩
  have hs : (∑ y, sliceProbability C y * geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2))) ≤
      ∑ y, sliceProbability C y * cellObjective (coordinateSlice C y) := by
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : (coordinateSlice C y).Nonempty
    · exact mul_le_mul_of_nonneg_left (geometricF_le (admissible_top_of_nonempty hy))
        (sliceProbability_nonneg C y)
    · simp only [sliceProbability_eq_zero_of_empty C y (Set.not_nonempty_iff_eq_empty.mp hy),
        zero_mul,le_refl]
  rw [← Finset.sum_mul,sum_sliceProbability C hC,one_mul] at hs
  simp only [cellObjective,mul_add,Finset.sum_add_distrib] at hs
  exact hs.trans (add_le_add le_rfl hl)

end
end PaperMath.CellProof
