module

public import PaperMath.Common.CandidateVerifier
public import PaperMath.Common.CandidateTrialCost

/-! Lemma C.1, final PDF physical pages 35--37: actual finite fresh-response
verification, all-root risks, expected calls, and a deterministic call cap. -/

@[expose] public section
namespace PaperMath
namespace CandidateVerifier
noncomputable section
open scoped Classical
open FiniteProductLaw CandidateTrials BSC

variable {ι : Type*} [Fintype ι]

def verificationTrials (t : ℝ) (H : ℕ) : ℕ := Nat.ceil (4 * t * (H : ℝ))

/-- The complete mathematical guarantees, on the same finite product procedure.
The acceptance rule and realized natural call count do not receive the truth. -/
structure Guarantees (q p : ι → ℝ) (z : ι → ZMod 2) (D : Set (ι → ZMod 2))
    (t : ℝ) (H : ℕ) : Prop where
  law_nonneg : ∀ x : ι → ZMod 2, ∀ w : Fin (verificationTrials t H) → Trial ι (verificationTrials t H),
    0 ≤ weight (trialLaw q p x z (verificationTrials t H)) w
  law_sum : ∀ x : ι → ZMod 2,
    (∑ w : Fin (verificationTrials t H) → Trial ι (verificationTrials t H),
      weight (trialLaw q p x z (verificationTrials t H)) w) = 1
  true_accept : (9 / 10 : ℝ) ≤
    expect (trialLaw q p z z (verificationTrials t H)) (verifierAccept p (verificationTrials t H))
  false_accept : ∀ x ∈ D, x ≠ z →
    expect (trialLaw q p x z (verificationTrials t H)) (verifierAccept p (verificationTrials t H)) ≤
      Real.exp (-(H : ℝ))
  expected_calls : ∀ x : ι → ZMod 2,
    expect (trialLaw q p x z (verificationTrials t H)) (verifierCalls p (verificationTrials t H)) ≤
      (2 ^ 28 : ℝ) * (t * (H : ℝ) + Real.log (2 + t * (H : ℝ)))
  pathwise_calls : ∀ w : Fin (verificationTrials t H) → Trial ι (verificationTrials t H),
    verifierCalls p (verificationTrials t H) w ≤
      (2 ^ 28 : ℝ) * (t * (H : ℝ)) * Real.log (2 + t * (H : ℝ))

/-- C.1 with an explicit universal constant 2^28. The distribution, response
law, fresh trials, stopped calls, and all performance bounds are constructed. -/
theorem appendix_C1 {z : ι → ZMod 2} {D : Set (ι → ZMod 2)}
    (_hz : z ∈ D) (hD : ¬ D.Subsingleton) {a : ι → ℝ}
    (ha : IsCertificate z D a) (hcap : ∀ i, a i ≤ 1)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (H : ℕ) (hH : 1 ≤ H) :
    1 ≤ certificateMass a ∧ certificateMass a ≤ (Fintype.card ι : ℝ) ∧
      ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
        (∀ i, ∃ n : ℕ, q i = (n : ℝ) /
          (2 : ℝ) ^ Nat.clog 2 (2 * Fintype.card ι ^ 2)) ∧
        Guarantees q p z D (certificateMass a) H := by
  have hne : ∃ y ∈ D, y ≠ z := by
    by_contra! hn
    exact hD (fun x hx y hy => (hn x hx).trans (hn y hy).symm)
  obtain ⟨y, hy, hyz⟩ := hne
  have ht := ha.one_le_mass hy hyz
  have htr : certificateMass a ≤ (Fintype.card ι : ℝ) := by
    calc
      _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hcap i)
      _ = _ := by simp
  obtain ⟨q, hq, hqs, hdyadic, hselect⟩ :=
    CertificateSampling.exists_dyadic_certificate_distribution ha hcap ⟨y, hy, hyz⟩
  refine ⟨ht, htr, q, hq, hqs, hdyadic, ?_⟩
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hx : 1 ≤ certificateMass a * (H : ℝ) := by nlinarith
  have hT : 1 ≤ verificationTrials (certificateMass a) H := by
    simpa only [verificationTrials, mul_assoc] using (trialCount_bounds hx).1
  have hcost := candidate_call_constants hx
  dsimp only at hcost
  have hceil : Nat.ceil (4 * (certificateMass a * (H : ℝ))) =
      verificationTrials (certificateMass a) H := by simp only [verificationTrials, mul_assoc]
  rw [hceil] at hcost
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x w
    exact weight_nonneg (trialLaw_nonneg q p hq hp x z _) w
  · intro x
    exact weight_sum (trialLaw_sum q p hqs hp x z _) _
  · exact verifier_true_acceptance_ge q p hq hqs hp z _ hT
  · intro x hxD hxz
    exact verifier_false_acceptance_le q p hq hqs hp x z ht hHr (hselect x hxD hxz)
  · intro x
    exact (verifier_expected_calls_le q p hq hqs hp x z _ hT).trans hcost.1
  · intro w
    exact (verifier_calls_cap p _ w).trans hcost.2

variable {ρ : Type*} [Fintype ρ]

/-- The finite binary linear-query extension in C.1. Feasibility is imposed
on the actual actions distinguishing each false truth; this also proves that
no false truth has the same query-response word as the proposed root. -/
theorem appendix_C1_linear_menu
    (L : (ι → ZMod 2) →ₗ[ZMod 2] (ρ → ZMod 2))
    {z : ι → ZMod 2} {D : Set (ι → ZMod 2)} (hz : z ∈ D) (hD : ¬ D.Subsingleton)
    {a : ρ → ℝ} (ha : ∀ i, 0 ≤ a i) (hcap : ∀ i, a i ≤ 1)
    (hfeasible : ∀ x ∈ D, x ≠ z → 1 ≤ ∑ i ∈ differingCoordinates (L z) (L x), a i)
    (p : ρ → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (H : ℕ) (hH : 1 ≤ H) :
    1 ≤ certificateMass a ∧ certificateMass a ≤ (Fintype.card ρ : ℝ) ∧
      ∃ q : ρ → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
        (∀ i, ∃ n : ℕ, q i = (n : ℝ) /
          (2 : ℝ) ^ Nat.clog 2 (2 * Fintype.card ρ ^ 2)) ∧
        Guarantees q p (L z) (L '' D) (certificateMass a) H ∧
        ∀ x ∈ D, x ≠ z →
          expect (trialLaw q p (L x) (L z) (verificationTrials (certificateMass a) H))
            (verifierAccept p (verificationTrials (certificateMass a) H)) ≤ Real.exp (-(H : ℝ)) := by
  have hdist : ∀ x ∈ D, x ≠ z → L x ≠ L z := by
    intro x hx hxz heq
    have h := hfeasible x hx hxz
    rw [heq] at h
    norm_num [differingCoordinates] at h
  have hne : ∃ y ∈ D, y ≠ z := by
    by_contra! hn
    exact hD (fun x hx y hy => (hn x hx).trans (hn y hy).symm)
  have himage : ¬ (L '' D).Subsingleton := by
    intro hsub
    obtain ⟨x, hx, hxz⟩ := hne
    exact hdist x hx hxz (hsub ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩)
  have hcert : IsCertificate (L z) (L '' D) a := by
    refine ⟨ha, ?_⟩
    rintro y ⟨x, hx, rfl⟩ hne'
    apply hfeasible x hx
    intro heq
    exact hne' (congrArg L heq)
  obtain ⟨ht, htr, q, hq, hqs, hdy, hG⟩ :=
    appendix_C1 (z := L z) (D := L '' D) (a := a) ⟨z, hz, rfl⟩ himage hcert hcap p hp H hH
  refine ⟨ht, htr, q, hq, hqs, hdy, hG, ?_⟩
  intro x hx hxz
  exact hG.false_accept (L x) ⟨x, hx, rfl⟩ (hdist x hx hxz)

end
end CandidateVerifier
end PaperMath
