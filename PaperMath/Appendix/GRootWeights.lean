module

public import PaperMath.Common.LinearPacking

/-!
The unnumbered root-dependent weighted-ball example on physical page 56
of the final PDF. All certificate and distance statements use the same
definitions as the linear packing argument.
-/

@[expose] public section

namespace PaperMath
namespace RootWeights

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

def unitWord (i : ι) : ι → ZMod 2 := Pi.single i 1

def unitWeight (i : ι) : ι → ℝ := Pi.single i 1

def cell : Set (ι → ZMod 2) := Set.range (unitWord (ι := ι))

def ball (i : ι) : Set (ι → ZMod 2) :=
  {z | weightedDistance (unitWeight i) (unitWord i) z ≤ 1 / 3}

omit [Fintype ι] in
theorem unitWord_injective : Function.Injective (unitWord (ι := ι)) := by
  intro i j hij
  by_contra hne
  have h := congrFun hij i
  simp [unitWord, hne] at h

theorem unitWeight_mass (i : ι) : certificateMass (unitWeight i) = 1 := by
  simp [certificateMass, unitWeight]

theorem unitWeight_distance (i : ι) (z : ι → ZMod 2) :
    weightedDistance (unitWeight i) (unitWord i) z = if z i = 1 then 0 else 1 := by
  by_cases hz : z i = 1
  · rw [ite_eq_left hz]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by
      intro heq
      subst j
      have hne := (Finset.mem_filter.mp hj).2
      exact hne (by simp [unitWord, hz])
    simp [unitWeight, hji]
  · rw [ite_eq_right hz]
    have hi : i ∈ differingCoordinates (unitWord i) z := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [unitWord] using Ne.symm hz⟩
    unfold weightedDistance
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [unitWeight]
    · intro j hj hji
      simp [unitWeight, hji]

theorem other_root_distance (i j : ι) (hij : i ≠ j) :
    weightedDistance (unitWeight i) (unitWord i) (unitWord j) = 1 := by
  rw [unitWeight_distance]
  simp [unitWord, hij]

theorem unitWeight_certificate (i : ι) : IsCertificate (unitWord i) cell (unitWeight i) := by
  constructor
  · intro j
    simp only [unitWeight, Pi.single_apply]
    split_ifs <;> norm_num
  · rintro y ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    change 1 ≤ weightedDistance (unitWeight i) (unitWord i) (unitWord j)
    rw [other_root_distance i j hij]

theorem tau_unitWord [Nontrivial ι] (i : ι) : tau (unitWord i) cell = 1 := by
  apply le_antisymm
  · simpa only [unitWeight_mass] using tau_le_certificate (unitWeight_certificate i)
  · obtain ⟨j, hji⟩ := exists_ne i
    exact one_le_tau (C := cell) ⟨j, rfl⟩ (fun h => hji (unitWord_injective h))

theorem unitWeight_optimal [Nontrivial ι] (i : ι) :
    ∀ a, IsCertificate (unitWord i) cell a → certificateMass (unitWeight i) ≤ certificateMass a := by
  intro a ha
  rw [unitWeight_mass, ← tau_unitWord i]
  exact tau_le_certificate ha

theorem ball_eq_half_cube (i : ι) : ball i = {z : ι → ZMod 2 | z i = 1} := by
  ext z
  simp only [ball, Set.mem_ofPred_eq, unitWeight_distance]
  by_cases hz : z i = 1 <;> norm_num [hz]

theorem allOnes_mem_ball (i : ι) : (fun _ : ι => (1 : ZMod 2)) ∈ ball i := by
  rw [ball_eq_half_cube]
  rfl

end
end RootWeights

noncomputable section
open scoped Classical

/-- The complete unnumbered example after Lemma G.1 (final PDF p.56):
the root-specific weights are optimal of mass one, yet their radius-1/3
balls are half-cubes with a common point, while distinct roots are distance one. -/
theorem appendix_G_root_dependent_balls (r : ℕ) (hr : 3 ≤ r) :
    (∀ i : Fin r,
      IsCertificate (RootWeights.unitWord i) RootWeights.cell (RootWeights.unitWeight i) ∧
      certificateMass (RootWeights.unitWeight i) = 1 ∧
      tau (RootWeights.unitWord i) RootWeights.cell = 1 ∧
      ∀ a, IsCertificate (RootWeights.unitWord i) RootWeights.cell a →
        certificateMass (RootWeights.unitWeight i) ≤ certificateMass a) ∧
    (∀ i : Fin r, RootWeights.ball i = {z : Fin r → ZMod 2 | z i = 1}) ∧
    (∀ i : Fin r, (fun _ : Fin r => (1 : ZMod 2)) ∈ RootWeights.ball i) ∧
    (∀ i j : Fin r, i ≠ j →
      weightedDistance (RootWeights.unitWeight i) (RootWeights.unitWord i) (RootWeights.unitWord j) = 1) := by
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨?_, RootWeights.ball_eq_half_cube, RootWeights.allOnes_mem_ball, RootWeights.other_root_distance⟩
  intro i
  exact ⟨RootWeights.unitWeight_certificate i, RootWeights.unitWeight_mass i,
    RootWeights.tau_unitWord i, RootWeights.unitWeight_optimal i⟩

end
end PaperMath
