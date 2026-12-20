module

public import PaperMath.Common.CertificateMinimum
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]

noncomputable section

open scoped Pointwise

/-- Closure under translations from a knowledge-kernel subspace. -/
def Saturated (C : Set (ι → ZMod 2)) (K : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  ∀ x ∈ C, ∀ v ∈ K, x + v ∈ C

omit [Fintype ι] in
theorem saturated_iff_add_eq (C : Set (ι → ZMod 2))
    (K : Submodule (ZMod 2) (ι → ZMod 2)) :
    Saturated C K ↔ C + (K : Set (ι → ZMod 2)) = C := by
  constructor
  · intro hs
    apply Set.Subset.antisymm
    · rintro x ⟨a, ha, v, hv, rfl⟩
      exact hs a ha v hv
    · intro x hx
      exact ⟨x, hx, 0, K.zero_mem, add_zero x⟩
  · intro heq x hx v hv
    rw [← heq]
    exact ⟨x, hx, v, hv, rfl⟩

omit [Fintype ι] in
theorem Saturated.image_add_eq {C : Set (ι → ZMod 2)}
    {K : Submodule (ZMod 2) (ι → ZMod 2)} (hs : Saturated C K)
    {v : ι → ZMod 2} (hv : v ∈ K) : (fun x => x + v) '' C = C := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact hs y hy v hv
  · intro x hx
    refine ⟨x - v, ?_, sub_add_cancel x v⟩
    simpa only [sub_eq_add_neg] using hs x hx (-v) (K.neg_mem hv)

/-- Equation (A.4). -/
theorem tau_saturated {C : Set (ι → ZMod 2)}
    {K : Submodule (ZMod 2) (ι → ZMod 2)} (hs : Saturated C K)
    (z : ι → ZMod 2) {v : ι → ZMod 2} (hv : v ∈ K) :
    tau (z + v) C = tau z C := by
  have h := tau_translate z v C
  rw [hs.image_add_eq hv] at h
  exact h

theorem Saturated.tau_threshold {C : Set (ι → ZMod 2)}
    {K : Submodule (ZMod 2) (ι → ZMod 2)} (hs : Saturated C K) (t : ℝ) :
    Saturated {z | z ∈ C ∧ tau z C ≤ t} K := by
  intro z hz v hv
  refine ⟨hs z hz.1 v hv, ?_⟩
  rw [tau_saturated hs z hv]
  exact hz.2

/-- The complete unnumbered certificate-properties paragraph preceding Lemma
A.2, final PDF physical page 19, including attainment and (A.4). -/
theorem appendix_A_certificate_properties (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    (∃ a, IsCertificate z C a ∧ (∀ i, a i ≤ 1) ∧ tau z C = certificateMass a) ∧
    (∀ a, IsCertificate z C a →
      IsCertificate z C (capWeights a) ∧ certificateMass (capWeights a) ≤ certificateMass a) ∧
    (∀ D ⊆ C, tau z D ≤ tau z C) ∧
    (∀ v, tau (z + v) ((fun x => x + v) '' C) = tau z C) ∧
    (∀ y ∈ C, y ≠ z → 1 ≤ tau z C) ∧
    (∀ K, Saturated C K → ∀ v ∈ K, tau (z + v) C = tau z C) ∧
    (∀ K, Saturated C K → ∀ t, Saturated {x | x ∈ C ∧ tau x C ≤ t} K) := by
  refine ⟨⟨optimalCertificate z C, (optimalCertificate_spec z C).1,
    (optimalCertificate_spec z C).2.1, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨ha.cap, capWeights_mass_le a⟩
  · intro D hD
    exact tau_mono hD
  · intro v
    exact tau_translate z v C
  · intro y hy hne
    exact one_le_tau hy hne
  · intro K hs v hv
    exact tau_saturated hs z hv
  · intro K hs t
    exact hs.tau_threshold t

end
end PaperMath
