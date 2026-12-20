module

public import PaperMath.Common.GeometricBasicBounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Finite counting behind the certificate lower bound (A.9)

Source: final PDF, physical page 20. Coordinates in I are hidden; a root is
isolated if its values outside I distinguish it from all other members of C.
The argument is finite combinatorics and makes no computational-complexity claim.
-/

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

def IsIsolatedOutside (I : Finset ι) (C : Finset (ι → ZMod 2)) (z : ι → ZMod 2) : Prop :=
  ∀ y ∈ C, (∀ i, i ∉ I → y i = z i) → y = z

def isolatedRoots (I : Finset ι) (C : Finset (ι → ZMod 2)) : Finset (ι → ZMod 2) :=
  C.filter (IsIsolatedOutside I C)

/-- Isolated roots have distinct records outside I. -/
theorem isolatedRoots_card_le (I : Finset ι) (C : Finset (ι → ZMod 2)) :
    (isolatedRoots I C).card ≤ 2 ^ (Fintype.card ι - I.card) := by
  let record : (isolatedRoots I C) → (↑(Iᶜ) → ZMod 2) := fun z i => z.val i.val
  have hinj : Function.Injective record := by
    intro z y heq
    apply Subtype.ext
    have hz := (Finset.mem_filter.mp z.property).2
    have hy := (Finset.mem_filter.mp y.property).1
    apply (hz y.val hy ?_).symm
    intro i hi
    exact (congrFun heq ⟨i, Finset.mem_compl.mpr hi⟩).symm
  have hcard := Fintype.card_le_of_injective record hinj
  simpa [ZMod.card, Finset.card_compl] using hcard

/-- Every certificate of a non-isolated root places mass at least one in I. -/
theorem IsCertificate.one_le_sum_of_not_isolated {I : Finset ι}
    {C : Finset (ι → ZMod 2)} {z : ι → ZMod 2} {a : ι → ℝ}
    (ha : IsCertificate z (C : Set (ι → ZMod 2)) a)
    (hiso : ¬ IsIsolatedOutside I C z) : 1 ≤ ∑ i ∈ I, a i := by
  simp only [IsIsolatedOutside, not_forall] at hiso
  obtain ⟨y, hy, hout, hne⟩ := hiso
  have hsub : differingCoordinates z y ⊆ I := by
    intro i hi
    have hdiff := (Finset.mem_filter.mp hi).2
    by_contra hnot
    exact hdiff (hout i hnot).symm
  exact (ha.2 y hy hne).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ha.1 i))

/-- Fixed-coordinate-set counting inequality before averaging over I. -/
theorem fixed_coordinates_certificate_sum (I : Finset ι) (C : Finset (ι → ZMod 2)) :
    (C.card : ℝ) - (2 : ℝ) ^ (Fintype.card ι - I.card) ≤
      ∑ z ∈ C, ∑ i ∈ I, optimalCertificate z (C : Set (ι → ZMod 2)) i := by
  let J := isolatedRoots I C
  have hJ : J ⊆ C := Finset.filter_subset _ _
  have hnonneg : ∀ z ∈ C, 0 ≤ ∑ i ∈ I, optimalCertificate z (C : Set (ι → ZMod 2)) i := by
    intro z hz
    exact Finset.sum_nonneg (fun i _ => (optimalCertificate_spec z (C : Set (ι → ZMod 2))).1.1 i)
  have hsum : ((C \ J).card : ℝ) ≤
      ∑ z ∈ C, ∑ i ∈ I, optimalCertificate z (C : Set (ι → ZMod 2)) i := by
    calc
      _ = ∑ _z ∈ C \ J, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ C \ J, ∑ i ∈ I, optimalCertificate z (C : Set (ι → ZMod 2)) i := by
        apply Finset.sum_le_sum
        intro z hz
        have hzC := (Finset.mem_sdiff.mp hz).1
        have hnot : ¬ IsIsolatedOutside I C z := by
          intro hiso
          exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzC, hiso⟩)
        exact (optimalCertificate_spec z (C : Set (ι → ZMod 2))).1.one_le_sum_of_not_isolated hnot
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun z hz _ => hnonneg z hz)
  have hcardJ : (J.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι - I.card) := by
    exact_mod_cast isolatedRoots_card_le I C
  have hcards : ((C \ J).card : ℝ) + (J.card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hJ
  linarith

/-- Each coordinate occurs in the same number of k-element coordinate sets. -/
theorem sum_powersetCard_coordinate_mass (k : ℕ) (hk : 1 ≤ k) (a : ι → ℝ) :
    (∑ I ∈ (Finset.univ : Finset ι).powersetCard k, ∑ i ∈ I, a i) =
      ((Fintype.card ι - 1).choose (k - 1) : ℝ) * ∑ i, a i := by
  have hcount (i : ι) :
      (((Finset.univ : Finset ι).powersetCard k).filter (fun I => i ∈ I)).card =
        (Fintype.card ι - 1).choose (k - 1) := by
    simpa using Finset.card_filter_powersetCard_subset ({i} : Finset ι) Finset.univ k
      (by simp) (by simpa using hk)
  calc
    _ = ∑ I ∈ (Finset.univ : Finset ι).powersetCard k,
        ∑ i, if i ∈ I then a i else 0 := by simp
    _ = ∑ i, ∑ I ∈ (Finset.univ : Finset ι).powersetCard k,
        if i ∈ I then a i else 0 := Finset.sum_comm
    _ = ∑ i, ((Fintype.card ι - 1).choose (k - 1) : ℝ) * a i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      simp [hcount i]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Equation (A.9) before division and conversion of cardinalities to real powers.
This statement includes every finite C, including the empty set. -/
theorem certificate_sum_counting_bound (C : Finset (ι → ZMod 2)) (k : ℕ)
    (hk : 1 ≤ k) (hkr : k ≤ Fintype.card ι) :
    (Fintype.card ι : ℝ) * ((C.card : ℝ) - (2 : ℝ) ^ (Fintype.card ι - k)) ≤
      (k : ℝ) * ∑ z ∈ C, tau z (C : Set (ι → ZMod 2)) := by
  have havg :
      ((Fintype.card ι).choose k : ℝ) *
          ((C.card : ℝ) - (2 : ℝ) ^ (Fintype.card ι - k)) ≤
        ((Fintype.card ι - 1).choose (k - 1) : ℝ) *
          ∑ z ∈ C, tau z (C : Set (ι → ZMod 2)) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι).powersetCard k)
      (fun I hI => fixed_coordinates_certificate_sum I C)
    have hleft :
        (∑ I ∈ (Finset.univ : Finset ι).powersetCard k,
          ((C.card : ℝ) - (2 : ℝ) ^ (Fintype.card ι - I.card))) =
        ((Fintype.card ι).choose k : ℝ) *
          ((C.card : ℝ) - (2 : ℝ) ^ (Fintype.card ι - k)) := by
      rw [Finset.sum_congr rfl (fun I hI => by rw [(Finset.mem_powersetCard.mp hI).2])]
      simp [Finset.card_powersetCard]
      ring
    rw [hleft, Finset.sum_comm] at h
    simp_rw [sum_powersetCard_coordinate_mass k hk] at h
    simpa only [tau, certificateMass, Finset.mul_sum] using h
  have hc : (0 : ℝ) < ((Fintype.card ι - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hkr 1)
  have hrelN : Fintype.card ι * (Fintype.card ι - 1).choose (k - 1) =
      (Fintype.card ι).choose k * k := by
    simpa only [Nat.sub_add_cancel (hk.trans hkr), Nat.sub_add_cancel hk] using
      Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (k - 1)
  have hrel : (Fintype.card ι : ℝ) * ((Fintype.card ι - 1).choose (k - 1) : ℝ) =
      ((Fintype.card ι).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hrelN
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ = (k : ℝ) * (((Fintype.card ι).choose k : ℝ) *
        ((C.card : ℝ) - (2 : ℝ) ^ (Fintype.card ι - k))) := by
      rw [← mul_assoc, mul_comm _ (Fintype.card ι : ℝ), hrel]
      ring
    _ ≤ (k : ℝ) * (((Fintype.card ι - 1).choose (k - 1) : ℝ) *
        ∑ z ∈ C, tau z (C : Set (ι → ZMod 2))) :=
      mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg k)
    _ = _ := by ring

/-- The cardinality form of (A.9), expressed using the paper's average certificate value. -/
theorem meanCertificate_counting_bound {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) (hkr : k ≤ Fintype.card ι) :
    (Fintype.card ι : ℝ) *
        ((C.toFinset.card : ℝ) - (2 : ℝ) ^ (Fintype.card ι - k)) ≤
      (C.toFinset.card : ℝ) * (k : ℝ) * meanCertificate C := by
  have hc : (C.toFinset.card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Set.toFinset_nonempty.mpr hC).card_pos
  have h := certificate_sum_counting_bound C.toFinset k hk hkr
  simp only [Set.coe_toFinset] at h
  calc
    _ ≤ (k : ℝ) * ∑ z ∈ C.toFinset, tau z C := h
    _ = _ := by
      unfold meanCertificate
      field_simp

/-- The normalized cardinality form of the average certificate bound. -/
theorem meanCertificate_ge_counting_fraction {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) (hkr : k ≤ Fintype.card ι) :
    (Fintype.card ι : ℝ) / (k : ℝ) *
        (1 - (2 : ℝ) ^ (Fintype.card ι - k) / (C.toFinset.card : ℝ)) ≤
      meanCertificate C := by
  have hc : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have heq : (Fintype.card ι : ℝ) / (k : ℝ) *
      (1 - (2 : ℝ) ^ (Fintype.card ι - k) / (C.toFinset.card : ℝ)) =
      ((Fintype.card ι : ℝ) *
        ((C.toFinset.card : ℝ) - (2 : ℝ) ^ (Fintype.card ι - k))) /
        ((C.toFinset.card : ℝ) * (k : ℝ)) := by
    field_simp
  rw [heq]
  exact (div_le_iff₀ (mul_pos hc hkpos)).mpr
    (by simpa only [mul_comm (meanCertificate C)] using
      meanCertificate_counting_bound hC k hk hkr)

end
end PaperMath
