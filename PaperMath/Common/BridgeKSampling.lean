module

public import PaperMath.Common.C2Attempt

/-! K.2 and C.1. The coordinate distribution is fixed for a whole block including all offsets and all proposed roots. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open C2 CandidateVerifier FiniteProductLaw CandidateTrials BSC CertificateSampling


namespace ResidualLesson
variable {ι : Type*} [Fintype ι]

def rounded (a : ι → ℝ) (i₀ : ι) : ι → ℝ :=
  distribution (fun i => a i / certificateMass a)
    (2 ^ Nat.clog 2 (2 * Fintype.card ι ^ 2)) i₀

theorem rounded_sum {z : ι → ZMod 2} {D : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z D a) (ht : 1 ≤ certificateMass a) (i₀ : ι) :
    ∑ i, rounded a i₀ i = 1 := by
  obtain ⟨hp,hs⟩ := normalized_weights ha (zero_lt_one.trans_le ht)
  exact distribution_sum _ _ _ (by positivity) hp hs

theorem test {z : ι → ZMod 2} {D : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z D a) (hcap : ∀ i, a i ≤ 1) (ht : 1 ≤ certificateMass a)
    (i₀ : ι) (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (H : ℕ) (hH : 1 ≤ H) :
    Guarantees (rounded a i₀) p z D (certificateMass a) H := by
  let q := rounded a i₀
  have hq : ∀ i, 0 ≤ q i := distribution_nonneg _ _ _
  have hqs : ∑ i, q i = 1 := rounded_sum ha ht i₀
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
    exact verifier_false_acceptance_le q p hq hqs hp x z ht hHr (certificate_subset_probability ha hcap (zero_lt_one.trans_le ht) _ i₀ (Nat.le_pow_clog (by norm_num) _) _ (ha.2 x hxD hxz))
  · intro x
    exact (verifier_expected_calls_le q p hq hqs hp x z _ hT).trans hcost.1
  · intro w
    exact (verifier_calls_cap p _ w).trans hcost.2

theorem fixed_law {D : Set (ι → ZMod 2)} (hD : ¬ D.Subsingleton)
    (a : ι → ℝ) (i₀ : ι)
    (ha : ∀ z ∈ D, IsCertificate z D a ∧ (∀ i, a i ≤ 1) ∧ certificateMass a = tau z D)
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (H : ℕ) (hH : 1 ≤ H) :
    1 ≤ certificateMass a ∧ certificateMass a ≤ (Fintype.card ι : ℝ) ∧
      ∃ F : VerifierFamily D p H, ∀ z, F.q z = rounded a i₀ := by
  obtain ⟨x,hx,y,hy,hne⟩ := Set.not_subsingleton_iff.mp hD
  have ht := (ha x hx).1.one_le_mass hy (Ne.symm hne)
  have ht' : certificateMass a ≤ (Fintype.card ι:ℝ) :=
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ha x hx).2.1 i)).trans_eq (by simp)
  refine ⟨ht,ht',⟨fun _ => rounded a i₀,fun _ => distribution_nonneg _ _ _,
    fun _ => rounded_sum (ha x hx).1 ht i₀,?_,?_⟩,fun _ => rfl⟩
  · intro z hz
    exact ht.trans_eq (ha z hz).2.2
  · intro z hz
    rw [← (ha z hz).2.2]
    exact test (ha z hz).1 (ha z hz).2.1 ht i₀ p hp H hH

end ResidualLesson

end
end PaperMath.Bridge
