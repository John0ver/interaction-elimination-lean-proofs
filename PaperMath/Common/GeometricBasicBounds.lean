module

public import PaperMath.Common.BinaryGeometry
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

/-- The all-ones certificate gives the coordinate-count upper bound. -/
theorem tau_le_card (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    tau z C ≤ (Fintype.card ι : ℝ) := by
  simpa [certificateMass] using tau_le_certificate (allOnes_certificate z C)

@[simp] theorem orthogonal_bot :
    orthogonal (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊤ := by
  ext x
  simp [mem_orthogonal_iff]

/-- Taking the zero teaching subspace gives G(W) ≤ r. -/
theorem geometricG_le_card (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricG W ≤ (Fintype.card ι : ℝ) := by
  have h := geometricG_le (W := W) (V := ⊥) bot_le
  simp [linearObjective] at h
  exact h.trans (tau_le_card 0 Set.univ)

/-- With at least one coordinate, every nonempty cell has objective at least one. -/
theorem one_le_cellObjective {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (hr : 1 ≤ Fintype.card ι) : 1 ≤ cellObjective C := by
  classical
  by_cases hsub : C.Subsingleton
  · obtain ⟨z, hz⟩ := hC
    rw [hsub.eq_singleton_of_mem hz, cellObjective_singleton]
    exact_mod_cast hr
  have hother : ∀ z ∈ C, ∃ y ∈ C, y ≠ z := by
    intro z hz
    by_contra! h
    exact hsub (fun a ha b hb => (h a ha).trans (h b hb).symm)
  have hcard : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
  have hsum : (C.toFinset.card : ℝ) ≤ ∑ z ∈ C.toFinset, tau z C := by
    calc
      _ = ∑ _z ∈ C.toFinset, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨y, hy, hne⟩ := hother z (Set.mem_toFinset.mp hz)
        exact one_le_tau hy hne
  have hm : 1 ≤ meanCertificate C := by
    exact (le_div_iff₀ hcard).mpr (by simpa using hsum)
  have hd := cellDeficit_nonneg hC
  unfold cellObjective
  linarith

/-- The dimension-positive lower bound in Lemma A.3. -/
theorem one_le_geometricF (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : 1 ≤ Fintype.card ι) : 1 ≤ geometricF W :=
  one_le_cellObjective (optimalCell_spec W).1.1 hr

/-- A binary subspace has one word for each assignment of its basis coordinates. -/
theorem card_binarySubspace (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    (V : Set (ι → ZMod 2)).toFinset.card = 2 ^ Module.finrank (ZMod 2) V := by
  classical
  rw [Set.toFinset_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  congr 1

theorem logb_card_binarySubspace (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    Real.logb 2 ((V : Set (ι → ZMod 2)).toFinset.card : ℝ) =
      (Module.finrank (ZMod 2) V : ℝ) := by
  classical
  rw [card_binarySubspace, Nat.cast_pow, Real.logb, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

/-- The cardinality deficit of a linear orthogonal cell is its codimension. -/
theorem cellDeficit_orthogonal (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    cellDeficit (orthogonal V : Set (ι → ZMod 2)) = (Module.finrank (ZMod 2) V : ℝ) := by
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := coordinatePairing (K := ZMod 2) (ι := ι)) V
  rw [coordinatePairing_nondegenerate.ker_eq_bot, inf_bot_eq] at hsum
  have hd : Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) (orthogonal V) =
      Fintype.card ι := by
    simp at hsum
    convert hsum using 2; congr 1
  have hdr : (Module.finrank (ZMod 2) V : ℝ) +
      (Module.finrank (ZMod 2) (orthogonal V) : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast hd
  rw [cellDeficit, logb_card_binarySubspace]
  linarith

omit [Fintype ι] in
theorem saturated_subspace (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    Saturated (V : Set (ι → ZMod 2)) V := by
  intro x hx y hy
  exact V.add_mem hx hy

/-- Translation makes the certificate value constant on a linear cell. -/
theorem meanCertificate_subspace (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    meanCertificate (V : Set (ι → ZMod 2)) = tau 0 (V : Set (ι → ZMod 2)) := by
  classical
  have ht : ∀ z ∈ (V : Set (ι → ZMod 2)).toFinset,
      tau z (V : Set (ι → ZMod 2)) = tau 0 (V : Set (ι → ZMod 2)) := by
    intro z hz
    simpa using tau_saturated (saturated_subspace V) 0 (Set.mem_toFinset.mp hz)
  unfold meanCertificate
  rw [Finset.sum_congr rfl ht]
  simp

theorem cellObjective_orthogonal (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    cellObjective (orthogonal V : Set (ι → ZMod 2)) = linearObjective V := by
  rw [cellObjective, cellDeficit_orthogonal, meanCertificate_subspace]
  rfl

/-- Any fixed-linear teaching cell is an admissible nonlinear cell. -/
theorem admissible_orthogonal_of_le {V W : Submodule (ZMod 2) (ι → ZMod 2)}
    (hVW : V ≤ W) : AdmissibleCell W (orthogonal V : Set (ι → ZMod 2)) := by
  refine ⟨⟨0, (orthogonal V).zero_mem⟩, ?_⟩
  intro x hx v hv
  apply (orthogonal V).add_mem hx
  exact LinearMap.BilinForm.orthogonal_le hVW hv

/-- Nonlinear optimization includes every fixed-linear teaching choice. -/
theorem geometricF_le_geometricG (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricF W ≤ geometricG W := by
  have h := geometricF_le (admissible_orthogonal_of_le (optimalSubspace_spec W).1)
  rw [cellObjective_orthogonal] at h
  exact h

end
end PaperMath
