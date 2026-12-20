module

public import PaperMath.Appendix.DOffsetExample
public import PaperMath.Appendix.C1

/-! Applying the actual finite C.1 verifier to the worked unknown-offset lesson.
The retry/fallback stage guarantee is a separate application of C.2. -/
@[expose] public section
namespace PaperMath
namespace OffsetExample
noncomputable section
open FiniteProductLaw CandidateVerifier
open scoped Classical

theorem decoded_verifier (ell a : ZMod 2) (z : BinaryWord 3) (hz : z ∈ decode ell a)
    (p : Fin 3 → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (H : ℕ) (hH : 1 ≤ H) :
    ∃ q : Fin 3 → ℝ,
      Guarantees q p z (decode ell a)
        (certificateMass (fun i => (certificateNat ell a z i : ℝ))) H := by
  have hc := (decoded_certificate ell a z hz).1
  have hcap : ∀ i, (certificateNat ell a z i : ℝ) ≤ 1 := fun i => by
    exact_mod_cast certificateNat_cap ell a z i
  obtain ⟨_, _, q, _, _, _, hG⟩ := appendix_C1 hz (decode_not_subsingleton ell a) hc hcap p hp H hH
  exact ⟨q, hG⟩

/-- All true worlds, including those different from the proposed root, have
the source O(H+log(2+H)) expected verification bound, with a universal constant. -/
theorem decoded_verifier_uniform_cost (ell a : ZMod 2) (z : BinaryWord 3)
    (hz : z ∈ decode ell a) (p : Fin 3 → ℝ)
    (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (H : ℕ) (hH : 1 ≤ H) :
    let t := certificateMass (fun i => (certificateNat ell a z i : ℝ))
    ∃ q : Fin 3 → ℝ, Guarantees q p z (decode ell a) t H ∧
      ∀ x : BinaryWord 3,
        expect (trialLaw q p x z (verificationTrials t H))
          (verifierCalls p (verificationTrials t H)) ≤
          (5 * 2 ^ 28 : ℝ) * ((H : ℝ) + Real.log (2 + (H : ℝ))) := by
  let t := certificateMass (fun i => (certificateNat ell a z i : ℝ))
  obtain ⟨q, hG⟩ := decoded_verifier ell a z hz p hp H hH
  refine ⟨q, hG, ?_⟩
  intro x
  have ht0 : 0 ≤ t := (decoded_certificate ell a z hz).1.mass_nonneg
  have ht : t ≤ 3 := (decoded_certificate ell a z hz).2
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hmul : t * (H : ℝ) ≤ 3 * (H : ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
  have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h
    exact h
  have hlog : Real.log (2 + t * (H : ℝ)) ≤ Real.log 3 + Real.log (2 + (H : ℝ)) := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : 2 + (H : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hln : 0 ≤ Real.log (2 + (H : ℝ)) := Real.log_nonneg (by linarith)
  have hcost := hG.expected_calls x
  change expect (trialLaw q p x z (verificationTrials t H)) (verifierCalls p (verificationTrials t H)) ≤
    (2 ^ 28 : ℝ) * (t * (H : ℝ) + Real.log (2 + t * (H : ℝ))) at hcost
  norm_num at hcost ⊢
  nlinarith

/-- The concrete wrong proposal in the source has certificate mass two, so
the same actual procedure gives its exp(-H) false-acceptance and all-root cost bounds. -/
theorem concrete_wrong_verifier (p : Fin 3 → ℝ)
    (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (H : ℕ) (hH : 1 ≤ H) :
    ∃ q : Fin 3 → ℝ, Guarantees q p ![0,1,1] (decode 0 1) 2 H ∧
      expect (trialLaw q p ![1,0,1] ![0,1,1] (verificationTrials 2 H))
        (verifierAccept p (verificationTrials 2 H)) ≤ Real.exp (-(H : ℝ)) := by
  have hz : (![0,1,1] : BinaryWord 3) ∈ decode 0 1 := by
    simp only [decode, Set.mem_ofPred_eq]
    decide
  obtain ⟨q, hG⟩ := decoded_verifier 0 1 ![0,1,1] hz p hp H hH
  rw [concrete_wrong_certificate_mass] at hG
  refine ⟨q, hG, ?_⟩
  apply hG.false_accept ![1,0,1]
  · simp only [decode, Set.mem_ofPred_eq]
    decide
  · decide

end
end OffsetExample
end PaperMath
