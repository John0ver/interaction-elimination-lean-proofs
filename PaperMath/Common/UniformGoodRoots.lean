module

public import PaperMath.Common.BinaryGeometry

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- The good-root cell retained at the start of D.1. -/
def uniformGoodRoots (C : Set (ι → ZMod 2)) : Set (ι → ZMod 2) :=
  {z | z ∈ C ∧ tau z C ≤ 2 * meanCertificate C}

theorem uniformGoodRoots_saturated {C : Set (ι → ZMod 2)}
    {K : Submodule (ZMod 2) (ι → ZMod 2)} (hC : Saturated C K) :
    Saturated (uniformGoodRoots C) K := hC.tau_threshold _

theorem one_le_meanCertificate {C : Set (ι → ZMod 2)} (hC : C.Nontrivial) :
    1 ≤ meanCertificate C := by
  have hcard : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC.nonempty).card_pos
  apply (le_div_iff₀ hcard).mpr
  calc
    1 * (C.toFinset.card : ℝ) = ∑ _z ∈ C.toFinset, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ C.toFinset, tau z C := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨y, hy, hne⟩ := hC.exists_ne z
      exact one_le_tau hy hne

/-- Uniform Markov extraction keeps at least half the original cell. -/
theorem uniformGoodRoots_half {C : Set (ι → ZMod 2)} (hC : C.Nontrivial) :
    (C.toFinset.card : ℝ) ≤ 2 * ((uniformGoodRoots C).toFinset.card : ℝ) := by
  let T := meanCertificate C
  let G := uniformGoodRoots C
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) (one_le_meanCertificate hC)
  have hpoint (z : ι → ZMod 2) (hz : z ∈ C.toFinset) :
      2 * T ≤ tau z C + if z ∈ G then 2 * T else 0 := by
    by_cases hg : z ∈ G
    · simp only [ite_eq_left hg]
      linarith [tau_nonneg z C]
    · have hbad : 2 * T < tau z C := by
        apply lt_of_not_ge
        exact fun hle => hg ⟨Set.mem_toFinset.mp hz, hle⟩
      simp only [ite_eq_right hg, add_zero]
      exact hbad.le
  have hsum := Finset.sum_le_sum hpoint
  have hfilter : C.toFinset.filter (fun z => z ∈ G) = G.toFinset := by
    ext z
    simp only [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hcard : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC.nonempty).card_pos
  have hmean : (∑ z ∈ C.toFinset, tau z C) = T * (C.toFinset.card : ℝ) := by
    exact (div_eq_iff hcard.ne').mp rfl
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter, hmean] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  change (C.toFinset.card : ℝ) ≤ 2 * (G.toFinset.card : ℝ)
  nlinarith

theorem uniformGoodRoots_nonempty {C : Set (ι → ZMod 2)} (hC : C.Nontrivial) :
    (uniformGoodRoots C).Nonempty := by
  have hhalf := uniformGoodRoots_half hC
  have hCpos : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC.nonempty).card_pos
  apply Set.toFinset_nonempty.mp
  apply Finset.card_pos.mp
  have hpos : (0 : ℝ) < (uniformGoodRoots C).toFinset.card := by linarith
  exact_mod_cast hpos

theorem uniformGoodRoots_tau {C : Set (ι → ZMod 2)} {z : ι → ZMod 2}
    (hz : z ∈ uniformGoodRoots C) : tau z (uniformGoodRoots C) ≤ 2 * meanCertificate C :=
  (tau_mono (fun _ hx => hx.1)).trans hz.2

@[simp] theorem uniformGoodRoots_singleton (z : ι → ZMod 2) :
    uniformGoodRoots ({z} : Set (ι → ZMod 2)) = {z} := by
  ext x
  simp [uniformGoodRoots, meanCertificate]
  rintro rfl
  simp

theorem uniformGoodRoots_half_of_nonempty {C : Set (ι → ZMod 2)} (hC : C.Nonempty) :
    (C.toFinset.card : ℝ) ≤ 2 * ((uniformGoodRoots C).toFinset.card : ℝ) := by
  by_cases hnt : C.Nontrivial
  · exact uniformGoodRoots_half hnt
  · have hsub : C.Subsingleton := Set.not_nontrivial_iff.mp hnt
    obtain ⟨z, hz⟩ := hC
    have heq : C = {z} := by
      ext x
      exact ⟨fun hx => hsub hx hz, fun hx => (Set.mem_singleton_iff.mp hx) ▸ hz⟩
    simp [heq]

theorem uniformGoodRoots_nonempty_of_nonempty {C : Set (ι → ZMod 2)} (hC : C.Nonempty) :
    (uniformGoodRoots C).Nonempty := by
  have hhalf := uniformGoodRoots_half_of_nonempty hC
  have hCpos : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
  apply Set.toFinset_nonempty.mp
  apply Finset.card_pos.mp
  have hpos : (0 : ℝ) < (uniformGoodRoots C).toFinset.card := by linarith
  exact_mod_cast hpos

end
end PaperMath
