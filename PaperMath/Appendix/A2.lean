module

public import PaperMath.Common.PosteriorDeficit
public import PaperMath.Common.ThresholdExtraction

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

/-- Lemma A.2, final PDF physical page 19. The probability distribution is
represented by its nonnegative, normalized masses on the finite binary cube.
The support assumption permits zero masses inside D. No positive dimension
assumption is needed. -/
theorem appendix_A2 (W : Submodule (ZMod 2) (ι → ZMod 2))
    (D : Set (ι → ZMod 2)) (hD : AdmissibleCell W D)
    (p : (ι → ZMod 2) → ℝ) (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hsupport : ∀ z, z ∉ D → p z = 0) :
    geometricF W ≤ 4 * (posteriorDeficit p + certificateExpectation p D) := by
  by_cases hnt : D.Nontrivial
  · have hG := certificateThreshold_nonempty hp hnorm hsupport hnt
    have hadmissible : AdmissibleCell W (certificateThreshold p D) :=
      ⟨hG, certificateThreshold_saturated p hD.2⟩
    have hF := (geometricF_le hadmissible).trans (cellObjective_threshold_le p D hG)
    have hdef := cellDeficit_le_of_half_mass p hp hnorm (certificateThreshold p D)
      (certificateThreshold_mass hp hnorm hsupport hnt)
    have hnonneg := posteriorDeficit_nonneg p hp hnorm
    have hT := one_le_certificateExpectation hp hnorm hsupport hnt
    linarith
  · obtain ⟨z, hDz⟩ := Set.exists_eq_singleton_iff_nonempty_subsingleton.mpr
      ⟨hD.1, Set.not_nontrivial_iff.mp hnt⟩
    have hsupport' : ∀ x, x ≠ z → p x = 0 := by
      intro x hx
      exact hsupport x (by simpa [hDz] using hx)
    have hdef := posteriorDeficit_singleton p z hnorm hsupport'
    have hF := geometricF_le hD
    rw [hDz, cellObjective_singleton] at hF
    have hT := certificateExpectation_nonneg hp D
    have hr : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    rw [hdef]
    linarith

end
end PaperMath
