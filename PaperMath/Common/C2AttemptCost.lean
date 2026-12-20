module

public import PaperMath.Common.C2Attempt

@[expose] public section
namespace PaperMath
namespace C2
noncomputable section
open scoped Classical
open CandidateVerifier BSC FiniteProductLaw
variable {ι : Type*} [Fintype ι]

/-- Exact expected call accounting for both accepted and rejected proposals. -/
theorem attempt_calls_moment {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n : ℕ) :
    (∑ u, attemptLaw F x n u * (attemptCalls D p H n u : ℝ)) =
      (Fintype.card ι : ℝ) * (n : ℝ) +
      ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
        if binaryMajorityWord s ∈ D then
          expect (trialLaw (F.q (binaryMajorityWord s)) p x (binaryMajorityWord s)
            (verificationTrials (tau (binaryMajorityWord s) D) H))
              (verifierCalls p (verificationTrials (tau (binaryMajorityWord s) D) H)) else 0 := by
  change (∑ u : AttemptTape D H n, FiniteKernelLaw.weight (wordObservationLaw p x n)
    (fun s => verificationLaw F x (binaryMajorityWord s)) u *
      (attemptCalls D p H n u : ℝ)) = _
  rw [FiniteKernelLaw.expect_sigma]
  have hinner (s : ι → Fin n → Bool) :
      (∑ w, verificationLaw F x (binaryMajorityWord s) w * (attemptCalls D p H n ⟨s, w⟩ : ℝ)) =
      (Fintype.card ι : ℝ) * (n : ℝ) +
        if binaryMajorityWord s ∈ D then
          expect (trialLaw (F.q (binaryMajorityWord s)) p x (binaryMajorityWord s)
            (verificationTrials (tau (binaryMajorityWord s) D) H))
              (verifierCalls p (verificationTrials (tau (binaryMajorityWord s) D) H)) else 0 := by
    by_cases hs : binaryMajorityWord s ∈ D
    · simp only [attemptCalls, hs, ite_true, Nat.cast_add, Nat.cast_mul, mul_add,
        Finset.sum_add_distrib]
      rw [← Finset.sum_mul, verificationLaw_sum F hp, one_mul]
      congr 1
      unfold expect
      apply Finset.sum_congr rfl
      intro w _
      rw [verifierCalls_eq_count]
      rfl
    · simp only [attemptCalls, hs, ite_false, add_zero, Nat.cast_mul]
      rw [← Finset.sum_mul, verificationLaw_sum F hp, one_mul]
  simp_rw [hinner]
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_mul, wordObservationLaw_sum, one_mul]

/-- C.1's all-truth expected verification cost is uniformly controlled by t0*H. -/
theorem verification_expected_calls_le {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hH : 1 ≤ H) {t0 : ℝ}
    (hcert : ∀ z ∈ D, tau z D ≤ t0) (x z : ι → ZMod 2) (hz : z ∈ D) :
    expect (trialLaw (F.q z) p x z (verificationTrials (tau z D) H))
      (verifierCalls p (verificationTrials (tau z D) H)) ≤ (3 * 2 ^ 28 : ℝ) * t0 * (H : ℝ) := by
  have ht := F.one_le_tau z hz
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hu : 1 ≤ tau z D * (H : ℝ) := by nlinarith
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + tau z D * (H : ℝ))
  have hupper := mul_le_mul_of_nonneg_right (hcert z hz) (Nat.cast_nonneg H (α := ℝ))
  have hmean := (F.guarantees z hz).expected_calls x
  nlinarith

/-- Uniform attempt cost includes proposals outside D and wrong candidates in D. -/
theorem attempt_expected_calls_le {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (hH : 1 ≤ H) {t0 : ℝ} (ht0 : 1 ≤ t0) (hcert : ∀ z ∈ D, tau z D ≤ t0)
    (x : ι → ZMod 2) (n : ℕ) :
    (∑ u, attemptLaw F x n u * (attemptCalls D p H n u : ℝ)) ≤
      (Fintype.card ι : ℝ) * (n : ℝ) + (3 * 2 ^ 28 : ℝ) * t0 * (H : ℝ) := by
  rw [attempt_calls_moment F hp]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
        ((3 * 2 ^ 28 : ℝ) * t0 * (H : ℝ)) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _
        (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
          (fun i => by linarith [(hp i).2]) x n s)
      split_ifs with hs
      · exact verification_expected_calls_le F hH hcert x _ hs
      · positivity
    _ = _ := by rw [← Finset.sum_mul, wordObservationLaw_sum, one_mul]

/-- Every path has a finite natural call cap, without discarding rejected paths. -/
theorem attemptCalls_bounded (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H n : ℕ) :
    ∃ cap : ℕ, ∀ u : AttemptTape D H n, attemptCalls D p H n u ≤ cap := by
  refine ⟨∑ u, attemptCalls D p H n u, ?_⟩
  intro u
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

end
end C2
end PaperMath
