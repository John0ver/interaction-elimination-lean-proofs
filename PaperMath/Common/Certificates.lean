module

public import PaperMath.Common.Knowledge
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]

noncomputable section

/-- Coordinates that distinguish two candidate words. -/
def differingCoordinates (z y : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun i => z i ≠ y i

def certificateMass (a : ι → ℝ) : ℝ := ∑ i, a i

/-- Feasibility in the paper's fractional certificate program (2.4).
The root need not be in `C` for these elementary feasibility properties. -/
def IsCertificate (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) (a : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧
    ∀ y ∈ C, y ≠ z → 1 ≤ ∑ i ∈ differingCoordinates z y, a i

def capWeights (a : ι → ℝ) (i : ι) : ℝ := min (a i) 1

omit [Fintype ι] in
theorem one_le_sum_cap (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : 1 ≤ ∑ i ∈ s, a i) :
    1 ≤ ∑ i ∈ s, min (a i) 1 := by
  classical
  by_cases hlarge : ∃ i ∈ s, 1 ≤ a i
  · obtain ⟨i, hi, hai⟩ := hlarge
    calc
      1 = min (a i) 1 := (min_eq_right hai).symm
      _ ≤ ∑ j ∈ s, min (a j) 1 :=
        Finset.single_le_sum (fun j hj => le_min (ha j) zero_le_one) hi
  · have heq : (∑ i ∈ s, min (a i) 1) = ∑ i ∈ s, a i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact min_eq_left (le_of_lt (lt_of_not_ge (fun h => hlarge ⟨i, hi, h⟩)))
    rw [heq]
    exact hs

theorem IsCertificate.cap {z : ι → ZMod 2} {C : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z C a) : IsCertificate z C (capWeights a) := by
  refine ⟨fun i => le_min (ha.1 i) zero_le_one, ?_⟩
  intro y hy hne
  exact one_le_sum_cap _ a ha.1 (ha.2 y hy hne)

omit [Fintype ι] in
theorem capWeights_le_one (a : ι → ℝ) (i : ι) : capWeights a i ≤ 1 := min_le_right _ _

theorem capWeights_mass_le (a : ι → ℝ) : certificateMass (capWeights a) ≤ certificateMass a := by
  apply Finset.sum_le_sum
  intro i hi
  exact min_le_left _ _

theorem IsCertificate.mono {z : ι → ZMod 2} {C D : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z C a) (hDC : D ⊆ C) : IsCertificate z D a :=
  ⟨ha.1, fun y hy hne => ha.2 y (hDC hy) hne⟩

theorem allOnes_certificate (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    IsCertificate z C (fun _ => 1) := by
  classical
  refine ⟨fun _ => zero_le_one, ?_⟩
  intro y hy hne
  have hex : ∃ i, z i ≠ y i := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, Ne.symm hi⟩
  obtain ⟨i, hi⟩ := hex
  have hmem : i ∈ differingCoordinates z y := by simp [differingCoordinates, hi]
  exact Finset.single_le_sum (fun j hj => (zero_le_one : (0 : ℝ) ≤ 1)) hmem

theorem singleton_zero_certificate (z : ι → ZMod 2) :
    IsCertificate z {z} (fun _ => 0) := by
  refine ⟨fun _ => le_refl 0, ?_⟩
  intro y hy hne
  exact False.elim (hne (Set.mem_singleton_iff.mp hy))

theorem IsCertificate.mass_nonneg {z : ι → ZMod 2} {C : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z C a) : 0 ≤ certificateMass a :=
  Finset.sum_nonneg fun i _hi => ha.1 i

theorem IsCertificate.one_le_mass {z y : ι → ZMod 2} {C : Set (ι → ZMod 2)}
    {a : ι → ℝ} (ha : IsCertificate z C a) (hy : y ∈ C) (hne : y ≠ z) :
    1 ≤ certificateMass a := by
  calc
    1 ≤ ∑ i ∈ differingCoordinates z y, a i := ha.2 y hy hne
    _ ≤ ∑ i, a i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i hi his => ha.1 i)

theorem differingCoordinates_add (z y v : ι → ZMod 2) :
    differingCoordinates (z + v) (y + v) = differingCoordinates z y := by
  classical
  ext i
  simp [differingCoordinates, Pi.add_apply]

theorem certificate_translate_iff (z v : ι → ZMod 2) (C : Set (ι → ZMod 2))
    (a : ι → ℝ) :
    IsCertificate (z + v) ((fun x => x + v) '' C) a ↔ IsCertificate z C a := by
  constructor
  · intro ha
    refine ⟨ha.1, ?_⟩
    intro y hy hne
    have hnew : y + v ≠ z + v := fun h => hne (add_right_cancel h)
    have h := ha.2 (y + v) ⟨y, hy, rfl⟩ hnew
    rw [differingCoordinates_add] at h
    exact h
  · intro ha
    refine ⟨ha.1, ?_⟩
    rintro y ⟨x, hx, rfl⟩ hne
    have hxz : x ≠ z := fun h => hne (congrArg (fun y => y + v) h)
    rw [differingCoordinates_add]
    exact ha.2 x hx hxz

end
end PaperMath
