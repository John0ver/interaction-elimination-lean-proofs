module

public import PaperMath.Common.NoiselessCertificateSampling

/-! The final PDF physical p.92, unnumbered fractional-verification paragraph.
The supplied candidate and exact coordinate observations are the mathematical
inputs. No bit/runtime claim or external verification theorem is used. -/

@[expose] public section
namespace PaperMath
namespace NoiselessVerification
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- Independent sampling of an attained capped fractional certificate gives
one-sided noiseless verification with alternative error at most exp(-1),
expected actual cost at most τ at every world, and exactly τ at the candidate.
This includes zero-dimensional and singleton cells without a positive-τ premise. -/
theorem appendix_M_noiseless_upper (z : ι → ZMod 2) (D : Set (ι → ZMod 2)) :
    ∃ p : (ι → Bool) → ℝ, ∃ t : (ι → Bool) → QueryTree ι,
      (∀ mask, 0 ≤ p mask) ∧ (∑ mask, p mask = 1) ∧
      acceptMass p t z = 1 ∧
      (∀ x ∈ D, x ≠ z → acceptMass p t x ≤ Real.exp (-1)) ∧
      (∀ x, expectedCalls p t x ≤ tau z D) ∧ expectedCalls p t z = tau z D ∧
      (∀ x mask, (t mask).calls x ≤ Fintype.card ι) ∧ (∀ mask, (t mask).Nonadaptive) := by
  let a := optimalCertificate z D
  have ha : IsCertificate z D a := (optimalCertificate_spec z D).1
  have hcap : ∀ i, a i ≤ 1 := (optimalCertificate_spec z D).2.1
  refine ⟨FractionalMask.law a, maskTree z,
    FractionalMask.law_nonneg a ha.1 hcap, FractionalMask.law_sum a ha.1 hcap,
    maskTree_complete a ha.1 hcap z, ?_, ?_, ?_, maskTree_calls_cap z, maskTree_nonadaptive z⟩
  · intro x hx hne
    apply (maskTree_false_accept_le a ha.1 hcap z x).trans
    exact Real.exp_le_exp.mpr (by linarith [ha.2 x hx hne])
  · intro x
    exact maskTree_expected_calls_le a ha.1 hcap z x
  · exact maskTree_expected_root_calls a ha.1 hcap z

/-- The converse holds for actual finite randomized adaptive exact-query
strategies. The conventional one-sided soundness threshold is one half. -/
theorem appendix_M_noiseless_lower {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (t : Ω → QueryTree ι) (z : ι → ZMod 2) (D : Set (ι → ZMod 2))
    (hcomplete : acceptMass p t z = 1)
    (hsound : ∀ x ∈ D, x ≠ z → acceptMass p t x ≤ 1 / 2) :
    IsCertificate z D (fun i => 2 * queryProbability p t z i) ∧
      tau z D / 2 ≤ expectedCalls p t z := by
  refine ⟨twice_queryProbability_certificate p hp t z D ?_, ?_⟩
  · intro x hx hne
    linarith [hsound x hx hne]
  · have h := sound_verifier_lower p hp hs t z D hcomplete hsound
    linarith

/-- Thus the actual verification strategies used in the upper construction
belong to the same sound-verifier class as the lower comparison. -/
theorem appendix_M_noiseless_fractional_verification (z : ι → ZMod 2)
    (D : Set (ι → ZMod 2)) :
    ∃ p : (ι → Bool) → ℝ, ∃ t : (ι → Bool) → QueryTree ι,
      (∀ mask, 0 ≤ p mask) ∧ (∑ mask, p mask = 1) ∧ acceptMass p t z = 1 ∧
      (∀ x ∈ D, x ≠ z → acceptMass p t x < 1 / 2) ∧
      expectedCalls p t z = tau z D ∧ (∀ x, expectedCalls p t x ≤ tau z D) ∧
      (∀ mask, (t mask).Nonadaptive) ∧
      ∀ (Ω : Type*) [Fintype Ω] (q : Ω → ℝ),
        (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) → ∀ s : Ω → QueryTree ι,
        acceptMass q s z = 1 → (∀ x ∈ D, x ≠ z → acceptMass q s x ≤ 1 / 2) →
          tau z D / 2 ≤ expectedCalls q s z := by
  obtain ⟨p, t, hp, hs, hc, he, hcost, hroot, _, hnon⟩ := appendix_M_noiseless_upper z D
  refine ⟨p, t, hp, hs, hc, ?_, hroot, hcost, hnon, ?_⟩
  · intro x hx hne
    exact (he x hx hne).trans_lt exp_neg_one_lt_half
  · intro Ω _ q hq hqs s hc hsnd
    exact (appendix_M_noiseless_lower q hq hqs s z D hc hsnd).2

end
end NoiselessVerification
end PaperMath
