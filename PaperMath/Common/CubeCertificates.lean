module

public import PaperMath.Common.CertificateMinimum

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

/-- Each coordinate flip is an alternative in the full binary cube. -/
theorem fullCube_certificate_weight_ge_one (z : ι → ZMod 2) (a : ι → ℝ)
    (ha : IsCertificate z Set.univ a) (i : ι) : 1 ≤ a i := by
  let y : ι → ZMod 2 := z + Pi.single i 1
  have hne : y ≠ z := by
    intro heq
    have hi := congrFun heq i
    simp [y] at hi
  have hdiff : differingCoordinates z y = {i} := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [differingCoordinates, y]
    · simp [differingCoordinates, y, Pi.single_apply, hji]
  have h := ha.2 y (Set.mem_univ _) hne
  simpa [hdiff] using h

/-- Exact fractional certificate cost of the whole binary cube. -/
theorem tau_univ (z : ι → ZMod 2) : tau z Set.univ = (Fintype.card ι : ℝ) := by
  apply le_antisymm
  · simpa [certificateMass] using tau_le_certificate (allOnes_certificate z Set.univ)
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => fullCube_certificate_weight_ge_one z (optimalCertificate z Set.univ)
        (optimalCertificate_spec z Set.univ).1 i)
    simpa [tau, certificateMass] using h

end
end PaperMath
