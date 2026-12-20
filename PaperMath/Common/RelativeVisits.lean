module

public import PaperMath.Common.FixedStage
public import PaperMath.Appendix.C2

/-! Use the stated mass even when it is strictly above the fractional optimum. Majority gives success 9/10 before verification. Rejection, false acceptance, retry and fallback use a common observation law. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open BSC CandidateVerifier FixedMass FiniteProductLaw
open C2 (acceptedWhen majoritySamples)
variable {ι : Type*} [Fintype ι] {T : ℝ}

section
variable (adjust : (ι → ZMod 2) → (ι → ZMod 2))

theorem majority_accept {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (n : ℕ) (x : ι → ZMod 2) (hx : x ∈ D)
    (hcorrect : 9/10 ≤ ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
      if adjust (binaryMajorityWord s) = x then 1 else 0) :
    (81 / 100 : ℝ) ≤ ∑ u, visitLaw adjust F x n u *
      acceptedWhen (fun z => z = x) (visitOutcome adjust D p T H n u) := by
  rw [visit_accepted_moment]
  have hpoint (s : ι → Fin n → Bool) :
      ((9 / 10 : ℝ) * if adjust (binaryMajorityWord s) = x then 1 else 0) ≤
        if adjust (binaryMajorityWord s) ∈ D ∧ adjust (binaryMajorityWord s) = x then
          expect (trialLaw (F.q (adjust (binaryMajorityWord s))) p x (adjust (binaryMajorityWord s))
            (verificationTrials T H))
              (verifierAccept p (verificationTrials T H)) else 0 := by
    by_cases hs : adjust (binaryMajorityWord s) = x
    · subst x
      simp only [hx, and_self, ite_true, mul_one]
      exact (F.guarantees _ hx).true_accept
    · simp only [hs, and_false, ite_false, mul_zero, le_refl]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (hpoint s)
      (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
        (fun i => by linarith [(hp i).2]) x n s))
  have heq : (∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
      ((9 / 10 : ℝ) * if adjust (binaryMajorityWord s) = x then 1 else 0)) =
      (9 / 10 : ℝ) * (∑ s, wordObservationLaw p x n s * if adjust (binaryMajorityWord s) = x then 1 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [heq] at hsum
  calc
    (81 / 100 : ℝ) ≤ (9 / 10 : ℝ) *
        (∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
          if adjust (binaryMajorityWord s) = x then 1 else 0) := by linarith
    _ ≤ _ := by
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      split_ifs <;> rfl

theorem majority_retry {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (n : ℕ) (x : ι → ZMod 2) (hx : x ∈ D)
    (hcorrect : 9/10 ≤ ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
      if adjust (binaryMajorityWord s) = x then 1 else 0) :
    (∑ u, visitLaw adjust F x n u * if visitOutcome adjust D p T H n u = none then 1 else 0) ≤ (1 : ℝ) / 5 := by
  have hpoint (u : Visit ι T H n) :
      (if visitOutcome adjust D p T H n u = none then (1 : ℝ) else 0) +
        acceptedWhen (fun z => z = x) (visitOutcome adjust D p T H n u) ≤ 1 := by
    cases visitOutcome adjust D p T H n u <;> simp [acceptedWhen]
    split_ifs <;> norm_num
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (hpoint u) (visitLaw_nonneg adjust F hp x n u))
  simp only [mul_add, Finset.sum_add_distrib, mul_one, visitLaw_sum adjust F hp x n] at hsum
  have hgood := majority_accept adjust F hp n x hx hcorrect
  change _ ≤ (1 : ℝ) / 5
  linarith

end

theorem prescribed_stage {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (hH : 1 ≤ H) (hr : 1 ≤ Fintype.card ι)
    (sigma : ℝ) (hs : 0 < sigma) (hs' : sigma ≤ 1)
    (J : ℕ) (x : ι → ZMod 2) (hx : x ∈ D) :
    let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
    let nf := majoritySamples (4 * (Fintype.card ι : ℝ) / sigma)
    (∑ u : Run ι T H n J nf, runLaw id F x n J nf u *
      if RetryFallback.retry (visitOutcome id D p T H n) J u.1 = none then 1 else 0) ≤ (1 / 5 : ℝ) ^ J ∧
    expect (visitLaw id F x n) (fun w : Fin J → Visit ι T H n =>
      (RetryFallback.attemptCalls (visitOutcome id D p T H n) (fun _ => 1) J w : ℝ)) ≤ 5 / 4 ∧
    (∑ u : Run ι T H n J nf, runLaw id F x n J nf u *
      if output id D p T H n J nf u = x then 0 else 1) ≤ (J : ℝ) * Real.exp (-(H : ℝ)) + sigma / 4 ∧
    (∑ u : Run ι T H n J nf, runLaw id F x n J nf u * (calls id D p T H n J nf u : ℝ)) ≤
      (5 / 4 : ℝ) * ((Fintype.card ι : ℝ) * (n : ℝ) + (3 * 2 ^ 28 : ℝ) * T * (H : ℝ)) +
        (1 / 5 : ℝ) ^ J * ((Fintype.card ι : ℝ) * (nf : ℝ)) := by
  classical
  let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
  let nf := majoritySamples (4 * (Fintype.card ι : ℝ) / sigma)
  have hwrong : RetryFallback.wrongSomeMass (visitLaw id F x n) (visitOutcome id D p T H n)
      (fun z => z = x) ≤ Real.exp (-(H : ℝ)) := by
    unfold RetryFallback.wrongSomeMass
    convert visit_wrong_mass_le id F hp x hx n using 1
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    cases visitOutcome id D p T H n u <;> simp [acceptedWhen]
  have hfb : (∑ s, wordObservationLaw p x nf s * if binaryMajorityWord s = x then 0 else 1) ≤ sigma / 4 := by
    have h := wordObservationLaw_fallback_error p (fun i => by linarith [(hp i).1])
      (fun i => (hp i).2) hr sigma hs hs' x
    simpa only [ite_not] using h
  have hfc : (∑ s, wordObservationLaw p x nf s * ((Fintype.card ι * nf : ℕ) : ℝ)) ≤
      (Fintype.card ι : ℝ) * (nf : ℝ) := by
    rw [← Finset.sum_mul, wordObservationLaw_sum, one_mul, Nat.cast_mul]
  have h := RetryFallback.retry_fallback_bounds
    (visitLaw_nonneg id F hp x n) (visitLaw_sum id F hp x n)
    (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
      (fun i => by linarith [(hp i).2]) x nf) (wordObservationLaw_sum p x nf)
    (visitOutcome id D p T H n) (visitCalls id D p T H n) (fun z => z = x)
    binaryMajorityWord (fun _ => Fintype.card ι * nf)
    (majority_retry id F hp n x hx (C2.word_proposal_correct_mass p hp hr x)) hwrong
    (visit_expected_calls_le id F hp hH x n) (εfb := sigma / 4) (by
      convert hfb using 1
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      split_ifs <;> rfl) hfc J
  simp only [RetryFallback.jointExpect_eq_sum] at h
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  convert h.2.2.1 using 1
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  dsimp only [output, n, nf]
  congr 1

end
end PaperMath.Relative
