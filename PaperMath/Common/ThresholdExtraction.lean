module

public import PaperMath.Common.GeometricObjectives

@[expose] public section

namespace PaperMath

open scoped Classical

variable {ι : Type*} [Fintype ι]

noncomputable section

/-- Expected fractional certificate cost under real probability weights. -/
def certificateExpectation (p : (ι → ZMod 2) → ℝ) (D : Set (ι → ZMod 2)) : ℝ :=
  ∑ z, p z * tau z D

/-- The saturated low-certificate cell used in Lemma A.2. -/
def certificateThreshold (p : (ι → ZMod 2) → ℝ) (D : Set (ι → ZMod 2)) :
    Set (ι → ZMod 2) :=
  {z | z ∈ D ∧ tau z D ≤ 2 * certificateExpectation p D}

theorem certificateExpectation_nonneg {p : (ι → ZMod 2) → ℝ}
    (hp : ∀ z, 0 ≤ p z) (D : Set (ι → ZMod 2)) :
    0 ≤ certificateExpectation p D := by
  unfold certificateExpectation
  exact Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (tau_nonneg z D)

theorem one_le_certificateExpectation {p : (ι → ZMod 2) → ℝ}
    {D : Set (ι → ZMod 2)} (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hsupport : ∀ z, z ∉ D → p z = 0) (hD : D.Nontrivial) :
    1 ≤ certificateExpectation p D := by
  classical
  rw [certificateExpectation, ← hnorm]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : z ∈ D
  · obtain ⟨y, hy, hne⟩ := hD.exists_ne z
    simpa using mul_le_mul_of_nonneg_left (one_le_tau hy hne) (hp z)
  · simp [hsupport z hz]

theorem certificateThreshold_mass {p : (ι → ZMod 2) → ℝ}
    {D : Set (ι → ZMod 2)} (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hsupport : ∀ z, z ∉ D → p z = 0) (hD : D.Nontrivial) :
    (1 : ℝ) / 2 ≤ ∑ z ∈ (certificateThreshold p D).toFinset, p z := by
  classical
  let T := certificateExpectation p D
  let G := certificateThreshold p D
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) (one_le_certificateExpectation hp hnorm hsupport hD)
  have hpoint (z : ι → ZMod 2) :
      p z * (2 * T) ≤ p z * tau z D + if z ∈ G then p z * (2 * T) else 0 := by
    by_cases hzG : z ∈ G
    · simp only [ite_eq_left hzG]
      exact le_add_of_nonneg_left (mul_nonneg (hp z) (tau_nonneg z D))
    · simp only [ite_eq_right hzG, add_zero]
      by_cases hzD : z ∈ D
      · have hzlarge : 2 * T < tau z D := by
          apply lt_of_not_ge
          intro hzle
          exact hzG ⟨hzD, hzle⟩
        exact mul_le_mul_of_nonneg_left hzlarge.le (hp z)
      · simp [hsupport z hzD]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hpoint z)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hnorm, one_mul] at hsum
  have hfilter : Finset.univ.filter (fun z => z ∈ G) = G.toFinset := by
    ext z
    simp
  have hite : (∑ z, if z ∈ G then p z * (2 * T) else 0) =
      (∑ z ∈ G.toFinset, p z) * (2 * T) := by
    rw [← Finset.sum_filter, hfilter, Finset.sum_mul]
  rw [hite] at hsum
  change 2 * T ≤ T + (∑ z ∈ G.toFinset, p z) * (2 * T) at hsum
  change (1 : ℝ) / 2 ≤ ∑ z ∈ G.toFinset, p z
  nlinarith

theorem certificateThreshold_nonempty {p : (ι → ZMod 2) → ℝ}
    {D : Set (ι → ZMod 2)} (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hsupport : ∀ z, z ∉ D → p z = 0) (hD : D.Nontrivial) :
    (certificateThreshold p D).Nonempty := by
  classical
  have hm := certificateThreshold_mass hp hnorm hsupport hD
  by_contra he
  have heq : certificateThreshold p D = ∅ := Set.not_nonempty_iff_eq_empty.mp he
  simp [heq] at hm
  linarith

theorem certificateThreshold_saturated (p : (ι → ZMod 2) → ℝ)
    {D : Set (ι → ZMod 2)} {K : Submodule (ZMod 2) (ι → ZMod 2)}
    (hD : Saturated D K) : Saturated (certificateThreshold p D) K :=
  hD.tau_threshold (2 * certificateExpectation p D)

theorem meanCertificate_threshold_le (p : (ι → ZMod 2) → ℝ)
    (D : Set (ι → ZMod 2)) (hG : (certificateThreshold p D).Nonempty) :
    meanCertificate (certificateThreshold p D) ≤ 2 * certificateExpectation p D := by
  classical
  let G := certificateThreshold p D
  have hcard : 0 < (G.toFinset.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hG)
  unfold meanCertificate
  apply (div_le_iff₀ hcard).mpr
  calc
    (∑ z ∈ G.toFinset, tau z G) ≤ ∑ _z ∈ G.toFinset, 2 * certificateExpectation p D := by
      apply Finset.sum_le_sum
      intro z hz
      have hzG : z ∈ G := Set.mem_toFinset.mp hz
      have hsub : G ⊆ D := fun _ hx => hx.1
      exact (tau_mono hsub).trans hzG.2
    _ = (2 * certificateExpectation p D) * (G.toFinset.card : ℝ) := by
      simp [mul_comm]

theorem cellObjective_threshold_le (p : (ι → ZMod 2) → ℝ)
    (D : Set (ι → ZMod 2)) (hG : (certificateThreshold p D).Nonempty) :
    cellObjective (certificateThreshold p D) ≤
      cellDeficit (certificateThreshold p D) + 2 * certificateExpectation p D := by
  unfold cellObjective
  linarith [meanCertificate_threshold_le p D hG]

end
end PaperMath
