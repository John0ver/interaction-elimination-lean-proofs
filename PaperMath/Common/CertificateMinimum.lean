module

public import PaperMath.Common.Certificates
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]

noncomputable section

def cappedCertificateSet (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) : Set (ι → ℝ) :=
  {a | IsCertificate z C a ∧ ∀ i, a i ≤ 1}

theorem cappedCertificateSet_nonempty (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    (cappedCertificateSet z C).Nonempty :=
  ⟨fun _ => 1, allOnes_certificate z C, fun _ => le_refl 1⟩

theorem continuous_certificateMass : Continuous (certificateMass (ι := ι)) := by
  exact continuous_finsetSum _ (fun i hi => continuous_apply i)

theorem isClosed_cappedCertificateSet (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    IsClosed (cappedCertificateSet z C) := by
  classical
  have hnonneg : IsClosed {a : ι → ℝ | ∀ i, 0 ≤ a i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hupper : IsClosed {a : ι → ℝ | ∀ i, a i ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
  have hconstraints : IsClosed {a : ι → ℝ |
      ∀ y ∈ C, y ≠ z → 1 ≤ ∑ i ∈ differingCoordinates z y, a i} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun y => isClosed_iInter fun hy => isClosed_iInter fun hne => ?_
    exact isClosed_le continuous_const
      (continuous_finsetSum _ (fun i hi => continuous_apply i))
  exact (hnonneg.inter hconstraints).inter hupper

theorem isCompact_cappedCertificateSet (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    IsCompact (cappedCertificateSet z C) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : ι → ℝ) 1)).of_isClosed_subset
    (isClosed_cappedCertificateSet z C)
  intro a ha
  exact ⟨ha.1.1, ha.2⟩

/-- The exact LP minimum exists, has all weights in [0,1], and minimizes over
all nonnegative certificates, including uncapped certificates. -/
theorem exists_optimalCertificate (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    ∃ a : ι → ℝ, IsCertificate z C a ∧ (∀ i, a i ≤ 1) ∧
      ∀ b, IsCertificate z C b → certificateMass a ≤ certificateMass b := by
  obtain ⟨a, ha, hmin⟩ := (isCompact_cappedCertificateSet z C).exists_isMinOn
    (cappedCertificateSet_nonempty z C) continuous_certificateMass.continuousOn
  refine ⟨a, ha.1, ha.2, ?_⟩
  intro b hb
  have hcap : capWeights b ∈ cappedCertificateSet z C := ⟨hb.cap, capWeights_le_one b⟩
  exact (hmin hcap).trans (capWeights_mass_le b)

def optimalCertificate (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) : ι → ℝ :=
  Classical.choose (exists_optimalCertificate z C)

theorem optimalCertificate_spec (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    IsCertificate z C (optimalCertificate z C) ∧
      (∀ i, optimalCertificate z C i ≤ 1) ∧
      ∀ b, IsCertificate z C b →
        certificateMass (optimalCertificate z C) ≤ certificateMass b :=
  Classical.choose_spec (exists_optimalCertificate z C)

/-- The paper's exact fractional certificate value τ(z,C), defined by its
attained minimum, rather than a potentially empty infimum. -/
def tau (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) : ℝ :=
  certificateMass (optimalCertificate z C)

theorem tau_le_certificate {z : ι → ZMod 2} {C : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z C a) : tau z C ≤ certificateMass a :=
  (optimalCertificate_spec z C).2.2 a ha

theorem tau_nonneg (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) : 0 ≤ tau z C :=
  (optimalCertificate_spec z C).1.mass_nonneg

theorem tau_mono {z : ι → ZMod 2} {C D : Set (ι → ZMod 2)} (hDC : D ⊆ C) :
    tau z D ≤ tau z C :=
  tau_le_certificate ((optimalCertificate_spec z C).1.mono hDC)

@[simp] theorem tau_singleton (z : ι → ZMod 2) : tau z {z} = 0 := by
  apply le_antisymm
  · have h := tau_le_certificate (singleton_zero_certificate z)
    simpa [certificateMass] using h
  · exact tau_nonneg z {z}

theorem one_le_tau {z y : ι → ZMod 2} {C : Set (ι → ZMod 2)}
    (hy : y ∈ C) (hne : y ≠ z) : 1 ≤ tau z C :=
  (optimalCertificate_spec z C).1.one_le_mass hy hne

theorem tau_translate (z v : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    tau (z + v) ((fun x => x + v) '' C) = tau z C := by
  apply le_antisymm
  · exact tau_le_certificate
      ((certificate_translate_iff z v C _).mpr (optimalCertificate_spec z C).1)
  · exact tau_le_certificate
      ((certificate_translate_iff z v C _).mp
        (optimalCertificate_spec (z + v) ((fun x => x + v) '' C)).1)

end
end PaperMath
