module

public import PaperMath.Common.CoordinateCells
public import PaperMath.Common.CoordinateSliceEntropy

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local instance coordinateSlicingDecidableEqSum : DecidableEq (ι ⊕ κ) := Classical.decEq _

/-- Restricting a genuine certificate to a fixed-coordinate slice is feasible. -/
theorem coordinateSlice_certificate {C : Set ((ι ⊕ κ) → ZMod 2)}
    {z : (ι ⊕ κ) → ZMod 2} {a : (ι ⊕ κ) → ℝ} (ha : IsCertificate z C a) :
    IsCertificate (z ∘ Sum.inl) (coordinateSlice C (z ∘ Sum.inr)) (a ∘ Sum.inl) := by
  refine ⟨fun i => ha.1 (Sum.inl i), ?_⟩
  intro x hx hne
  let y : (ι ⊕ κ) → ZMod 2 := Sum.elim x (z ∘ Sum.inr)
  have hy : y ∈ C := hx
  have hne' : y ≠ z := by
    intro h
    apply hne
    funext i
    exact congrFun h (Sum.inl i)
  have h := ha.2 y hy hne'
  rw [differing_mass_sum] at h
  have hyI : y ∘ Sum.inl = x := rfl
  have hyJ : y ∘ Sum.inr = z ∘ Sum.inr := rfl
  rw [hyI, hyJ] at h
  simpa [differingCoordinates] using h

theorem coordinateSlice_tau_le (C : Set ((ι ⊕ κ) → ZMod 2))
    (x : ι → ZMod 2) (y : κ → ZMod 2) :
    tau x (coordinateSlice C y) ≤ tau (Sum.elim x y) C := by
  let z : (ι ⊕ κ) → ZMod 2 := Sum.elim x y
  let a := optimalCertificate z C
  have ha : IsCertificate z C a := (optimalCertificate_spec z C).1
  have hsmall := tau_le_certificate (coordinateSlice_certificate ha)
  have hj : 0 ≤ certificateMass (a ∘ Sum.inr) := Finset.sum_nonneg (fun j _ => ha.1 (Sum.inr j))
  change tau x (coordinateSlice C y) ≤ certificateMass a
  rw [certificateMass_sum]
  exact le_add_of_le_of_nonneg hsmall hj

theorem sliceProbability_mul_meanCertificate (C : Set ((ι ⊕ κ) → ZMod 2))
    (hC : C.Nonempty) (y : κ → ZMod 2) :
    sliceProbability C y * meanCertificate (coordinateSlice C y) =
      (∑ x ∈ (coordinateSlice C y).toFinset, tau x (coordinateSlice C y)) /
        (C.toFinset.card : ℝ) := by
  by_cases hy : (coordinateSlice C y).Nonempty
  · have hN : (C.toFinset.card : ℝ) ≠ 0 := by
      exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos.ne'
    have hNy : ((coordinateSlice C y).toFinset.card : ℝ) ≠ 0 := by
      exact_mod_cast (Set.toFinset_nonempty.mpr hy).card_pos.ne'
    unfold sliceProbability meanCertificate
    field_simp
  · have he : coordinateSlice C y = ∅ := Set.not_nonempty_iff_eq_empty.mp hy
    simp [he, sliceProbability_eq_zero_of_empty C y he]

/-- Averaging actual restricted certificates can only decrease their mass. -/
theorem sum_sliceProbability_mul_meanCertificate_le
    (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty) :
    (∑ y, sliceProbability C y * meanCertificate (coordinateSlice C y)) ≤ meanCertificate C := by
  simp_rw [sliceProbability_mul_meanCertificate C hC]
  rw [← Finset.sum_div]
  have hs : (∑ y, ∑ x ∈ (coordinateSlice C y).toFinset, tau x (coordinateSlice C y)) ≤
      ∑ y, ∑ x ∈ (coordinateSlice C y).toFinset, tau (Sum.elim x y) C := by
    apply Finset.sum_le_sum
    intro y hy
    exact Finset.sum_le_sum (fun x _ => coordinateSlice_tau_le C x y)
  rw [sum_coordinateSlices C (fun z => tau z C)] at hs
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

theorem sum_sliceProbability_mul_cellObjective_le
    (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty) :
    (∑ y, sliceProbability C y * cellObjective (coordinateSlice C y)) ≤ cellObjective C := by
  simp only [cellObjective, mul_add, Finset.sum_add_distrib]
  exact add_le_add (sum_sliceProbability_mul_cellDeficit_le C hC)
    (sum_sliceProbability_mul_meanCertificate_le C hC)

/-- Every nonempty cell contains a coordinate slice whose averaged objective
dominates the optimal complete-knowledge value in the retained coordinates. -/
theorem geometricF_top_le_cellObjective_sum
    (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty) :
    geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) ≤ cellObjective C := by
  have hs : (∑ y, sliceProbability C y * geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2))) ≤
      ∑ y, sliceProbability C y * cellObjective (coordinateSlice C y) := by
    apply Finset.sum_le_sum
    intro y hy
    by_cases hs : (coordinateSlice C y).Nonempty
    · exact mul_le_mul_of_nonneg_left (geometricF_le (admissible_top_of_nonempty hs))
        (sliceProbability_nonneg C y)
    · rw [sliceProbability_eq_zero_of_empty C y (Set.not_nonempty_iff_eq_empty.mp hs)]
      simp
  rw [← Finset.sum_mul, sum_sliceProbability C hC, one_mul] at hs
  exact hs.trans (sum_sliceProbability_mul_cellObjective_le C hC)

theorem geometricF_top_sum_le :
    geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) ≤
      geometricF (⊤ : Submodule (ZMod 2) ((ι ⊕ κ) → ZMod 2)) :=
  geometricF_top_le_cellObjective_sum _ (optimalCell_spec _).1.1

omit [Fintype ι] [Fintype κ] in
/-- Complete-knowledge nonlinear geometry is monotone in the ambient dimension. -/
theorem geometricF_top_fin_mono {h r : ℕ} (hr : h ≤ r) :
    geometricF (⊤ : Submodule (ZMod 2) (Fin h → ZMod 2)) ≤
      geometricF (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) := by
  let e : Fin h ⊕ Fin (r - h) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  rw [← geometricF_top_equiv e]
  exact geometricF_top_sum_le

end
end PaperMath
