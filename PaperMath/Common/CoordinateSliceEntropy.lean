module

public import PaperMath.Common.GeometricObjectives
public import PaperMath.Common.FiniteEntropy
public import Mathlib.Algebra.BigOperators.Field

/-! Actual finite slices of a uniform cell, for equation (A.22), final PDF p.22. -/

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local instance : DecidableEq (ι ⊕ κ) := Classical.decEq _

/-- Fix the κ coordinates and retain the ι coordinates. -/
def coordinateSlice (C : Set ((ι ⊕ κ) → ZMod 2)) (y : κ → ZMod 2) :
    Set (ι → ZMod 2) := {x | Sum.elim x y ∈ C}

/-- The actual marginal law induced by the uniform distribution on C. -/
def sliceProbability (C : Set ((ι ⊕ κ) → ZMod 2)) (y : κ → ZMod 2) : ℝ :=
  ((coordinateSlice C y).toFinset.card : ℝ) / (C.toFinset.card : ℝ)

/-- Every element of C belongs to exactly its own coordinate slice. -/
def coordinateSliceEquiv (C : Set ((ι ⊕ κ) → ZMod 2)) :
    C ≃ Σ y : κ → ZMod 2, coordinateSlice C y where
  toFun z := ⟨z.val ∘ Sum.inr, ⟨z.val ∘ Sum.inl, by
    change Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr) ∈ C
    have h : Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr) = z.val := by
      funext i
      cases i <;> rfl
    rw [h]
    exact z.property⟩⟩
  invFun p := ⟨Sum.elim p.2.val p.1, p.2.property⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    cases i <;> rfl
  right_inv p := by
    cases p
    rfl

theorem coordinateSlice_card_sum (C : Set ((ι ⊕ κ) → ZMod 2)) :
    (∑ y : κ → ZMod 2, (coordinateSlice C y).toFinset.card) = C.toFinset.card := by
  have h := Fintype.card_congr (coordinateSliceEquiv C)
  simpa only [Fintype.card_sigma, Set.toFinset_card] using h.symm

/-- Reassemble finite sums over all slices into the original cell sum. -/
theorem sum_coordinateSlices (C : Set ((ι ⊕ κ) → ZMod 2))
    (f : ((ι ⊕ κ) → ZMod 2) → ℝ) :
    (∑ y, ∑ x ∈ (coordinateSlice C y).toFinset, f (Sum.elim x y)) =
      ∑ z ∈ C.toFinset, f z := by
  calc
    _ = ∑ y, ∑ x : coordinateSlice C y, f (Sum.elim x.val y) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact (Finset.sum_set_coe (f := fun x => f (Sum.elim x y)) (coordinateSlice C y)).symm
    _ = ∑ z : C, f z.val := by
      calc
        _ = ∑ p : Σ y : κ → ZMod 2, coordinateSlice C y, f (Sum.elim p.2.val p.1) := by
          rw [Fintype.sum_sigma]
        _ = _ := Fintype.sum_equiv (coordinateSliceEquiv C).symm _ _ (fun p => rfl)
    _ = _ := Finset.sum_set_coe C

theorem sliceProbability_nonneg (C : Set ((ι ⊕ κ) → ZMod 2)) (y : κ → ZMod 2) :
    0 ≤ sliceProbability C y := by
  unfold sliceProbability
  positivity

theorem sum_sliceProbability (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty) :
    ∑ y, sliceProbability C y = 1 := by
  have hN : (C.toFinset.card : ℝ) ≠ 0 := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos.ne'
  unfold sliceProbability
  rw [← Finset.sum_div, ← Nat.cast_sum, coordinateSlice_card_sum, div_self hN]

theorem sliceProbability_eq_zero_of_empty (C : Set ((ι ⊕ κ) → ZMod 2))
    (y : κ → ZMod 2) (hy : coordinateSlice C y = ∅) : sliceProbability C y = 0 := by
  simp [sliceProbability, hy]

omit [Fintype ι] [Fintype κ] in
theorem negMulLog_div_card (x n : ℝ) :
    Real.negMulLog (x / n) = (x / n) * Real.log n - (x / n) * Real.log x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hn : n = 0
  · simp [hn]
  rw [Real.negMulLog, Real.log_div hx hn]
  ring

/-- Entropy of the true slice marginal, including zero-cardinality slices. -/
theorem slice_entropy_card_identity (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty) :
    finiteEntropy (sliceProbability C) = Real.log (C.toFinset.card : ℝ) -
      ∑ y, sliceProbability C y * Real.log ((coordinateSlice C y).toFinset.card : ℝ) := by
  unfold finiteEntropy
  calc
    _ = ∑ y, (sliceProbability C y * Real.log (C.toFinset.card : ℝ) -
        sliceProbability C y * Real.log ((coordinateSlice C y).toFinset.card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact negMulLog_div_card _ _
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_sliceProbability C hC, one_mul]

/-- The marginal entropy cannot exceed the number of fixed binary coordinates. -/
theorem slice_entropy_bits_le (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty) :
    finiteEntropy (sliceProbability C) / Real.log 2 ≤ (Fintype.card κ : ℝ) := by
  have h := finiteEntropy_le_log_card (sliceProbability C)
    (sliceProbability_nonneg C) (sum_sliceProbability C hC)
  have hcard : Real.log (Fintype.card (κ → ZMod 2) : ℝ) =
      (Fintype.card κ : ℝ) * Real.log 2 := by
    simp [ZMod.card, Real.log_pow]
  rw [hcard] at h
  exact (div_le_iff₀ (Real.log_pos (by norm_num))).mpr h

/-- The weighted slice deficit equals the retained dimension minus conditional entropy. -/
theorem slice_deficit_average_identity (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty) :
    (∑ y, sliceProbability C y * cellDeficit (coordinateSlice C y)) =
      (Fintype.card ι : ℝ) - Real.logb 2 (C.toFinset.card : ℝ) +
        finiteEntropy (sliceProbability C) / Real.log 2 := by
  have h := slice_entropy_card_identity C hC
  have hsum : (∑ y, sliceProbability C y * Real.logb 2 ((coordinateSlice C y).toFinset.card : ℝ)) =
      (Real.log (C.toFinset.card : ℝ) - finiteEntropy (sliceProbability C)) / Real.log 2 := by
    simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
    congr 1
    linarith
  calc
    _ = (Fintype.card ι : ℝ) -
        ∑ y, sliceProbability C y * Real.logb 2 ((coordinateSlice C y).toFinset.card : ℝ) := by
      simp only [cellDeficit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_sliceProbability C hC, one_mul]
    _ = _ := by rw [hsum, Real.logb]; ring

/-- Equation (A.22)'s deficit comparison, proved from actual uniform-cell slice sizes. -/
theorem sum_sliceProbability_mul_cellDeficit_le
    (C : Set ((ι ⊕ κ) → ZMod 2)) (hC : C.Nonempty) :
    (∑ y, sliceProbability C y * cellDeficit (coordinateSlice C y)) ≤ cellDeficit C := by
  rw [slice_deficit_average_identity C hC]
  have h := slice_entropy_bits_le C hC
  unfold cellDeficit
  rw [Fintype.card_sum, Nat.cast_add]
  linarith

end
end PaperMath
