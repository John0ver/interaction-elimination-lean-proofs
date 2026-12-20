module

public import PaperMath.Appendix.C1
public import PaperMath.Common.CertificateMinimum
public import PaperMath.Common.WordObservationLaw
public import PaperMath.Common.FiniteKernelLaw

@[expose] public section
namespace PaperMath
namespace C2
noncomputable section
open scoped Classical
open CandidateVerifier BSC FiniteProductLaw
variable {ι : Type*} [Fintype ι]

/-- A fixed family of the actual C.1 verifiers, chosen publicly for each possible
candidate. Only the response laws below depend on the unknown truth. -/
structure VerifierFamily (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H : ℕ) where
  q : (ι → ZMod 2) → ι → ℝ
  q_nonneg : ∀ z i, 0 ≤ q z i
  q_sum : ∀ z, ∑ i, q z i = 1
  one_le_tau : ∀ z ∈ D, 1 ≤ tau z D
  guarantees : ∀ z ∈ D, Guarantees (q z) p z D (tau z D) H

/-- This family is derived from C.1 and attained certificates, not postulated. -/
theorem exists_verifierFamily (D : Set (ι → ZMod 2)) (hD : ¬ D.Subsingleton)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (H : ℕ) (hH : 1 ≤ H) :
    Nonempty (VerifierFamily D p H) := by
  have hex (z : ι → ZMod 2) (hz : z ∈ D) :
      1 ≤ tau z D ∧ ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
        Guarantees q p z D (tau z D) H := by
    obtain ⟨ht, _, q, hq, hqs, _, hg⟩ := appendix_C1 hz hD
      (optimalCertificate_spec z D).1 (optimalCertificate_spec z D).2.1 p hp H hH
    exact ⟨ht, q, hq, hqs, hg⟩
  obtain ⟨z₀, hz₀⟩ := (Set.not_subsingleton_iff.mp hD).nonempty
  choose q hqn hqs hqg using (fun z hz => (hex z hz).2)
  let qall : (ι → ZMod 2) → ι → ℝ := fun z => if hz : z ∈ D then q z hz else q z₀ hz₀
  refine ⟨{ q := qall, q_nonneg := ?_, q_sum := ?_, one_le_tau := ?_, guarantees := ?_ }⟩
  · intro z i
    dsimp [qall]
    split <;> exact hqn _ _ i
  · intro z
    dsimp [qall]
    split <;> exact hqs _ _
  · exact fun z hz => (hex z hz).1
  · intro z hz
    simpa only [qall, dite_eq_left hz] using hqg z hz

abbrev VerificationTape (D : Set (ι → ZMod 2)) (H : ℕ) (z : ι → ZMod 2) :=
  Fin (verificationTrials (tau z D) H) → Trial ι (verificationTrials (tau z D) H)

/-- A proposal observation tape and a fresh verification tape for its proposed
root. Tapes assigned to rejected outside-D proposals are never read or charged. -/
abbrev AttemptTape (D : Set (ι → ZMod 2)) (H n : ℕ) :=
  Σ s : ι → Fin n → Bool, VerificationTape D H (binaryMajorityWord s)

def verificationLaw {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (x z : ι → ZMod 2) (w : VerificationTape D H z) : ℝ :=
  weight (trialLaw (F.q z) p x z (verificationTrials (tau z D) H)) w

def attemptLaw {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (x : ι → ZMod 2) (n : ℕ) (u : AttemptTape D H n) : ℝ :=
  FiniteKernelLaw.weight (wordObservationLaw p x n)
    (fun s => verificationLaw F x (binaryMajorityWord s)) u

def attemptOutcome (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H n : ℕ)
    (u : AttemptTape D H n) : Option (ι → ZMod 2) :=
  if binaryMajorityWord u.1 ∈ D ∧
      (∀ i, trialReject p (verificationTrials (tau (binaryMajorityWord u.1) D) H) (u.2 i) = false)
    then some (binaryMajorityWord u.1) else none

def attemptCalls (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H n : ℕ)
    (u : AttemptTape D H n) : ℕ :=
  Fintype.card ι * n + if binaryMajorityWord u.1 ∈ D then
    callCount p (verificationTrials (tau (binaryMajorityWord u.1) D) H)
      (verificationTrials (tau (binaryMajorityWord u.1) D) H) u.2 else 0

theorem verificationLaw_nonneg {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) (w : VerificationTape D H z) : 0 ≤ verificationLaw F x z w :=
  weight_nonneg (trialLaw_nonneg (F.q z) p (F.q_nonneg z) hp x z _) w

theorem verificationLaw_sum {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) : ∑ w, verificationLaw F x z w = 1 :=
  weight_sum (trialLaw_sum (F.q z) p (F.q_sum z) hp x z _) _

theorem attemptLaw_nonneg {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n : ℕ) (u : AttemptTape D H n) : 0 ≤ attemptLaw F x n u :=
  FiniteKernelLaw.weight_nonneg
    (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
      (fun i => by linarith [(hp i).2]) x n)
    (fun s w => verificationLaw_nonneg F hp x (binaryMajorityWord s) w) u

theorem attemptLaw_sum {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n : ℕ) : ∑ u, attemptLaw F x n u = 1 :=
  FiniteKernelLaw.weight_sum (wordObservationLaw_sum p x n)
    (fun s => verificationLaw_sum F hp x (binaryMajorityWord s))

def acceptedWhen (P : (ι → ZMod 2) → Prop) : Option (ι → ZMod 2) → ℝ
  | none => 0
  | some z => if P z then 1 else 0

omit [Fintype ι] in
theorem acceptedWhen_nonneg (P : (ι → ZMod 2) → Prop) (o : Option (ι → ZMod 2)) :
    0 ≤ acceptedWhen P o := by cases o <;> simp [acceptedWhen]; split_ifs <;> norm_num

omit [Fintype ι] in
theorem acceptedWhen_eq_indicator (P : (ι → ZMod 2) → Prop) (o : Option (ι → ZMod 2)) :
    acceptedWhen P o = if ∃ z, o = some z ∧ P z then 1 else 0 := by
  cases o <;> simp [acceptedWhen]

/-- Exact mixture formula for any property of the first attempt's accepted root. -/
theorem attempt_accepted_moment {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (x : ι → ZMod 2) (n : ℕ) (P : (ι → ZMod 2) → Prop) :
    (∑ u, attemptLaw F x n u * acceptedWhen P (attemptOutcome D p H n u)) =
      ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
        if binaryMajorityWord s ∈ D ∧ P (binaryMajorityWord s) then
          expect (trialLaw (F.q (binaryMajorityWord s)) p x (binaryMajorityWord s)
            (verificationTrials (tau (binaryMajorityWord s) D) H))
              (verifierAccept p (verificationTrials (tau (binaryMajorityWord s) D) H)) else 0 := by
  change (∑ u : AttemptTape D H n, FiniteKernelLaw.weight (wordObservationLaw p x n)
    (fun s => verificationLaw F x (binaryMajorityWord s)) u *
      acceptedWhen P (attemptOutcome D p H n u)) = _
  rw [FiniteKernelLaw.expect_sigma]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  have hpoint (w : VerificationTape D H (binaryMajorityWord s)) :
      acceptedWhen P (attemptOutcome D p H n ⟨s, w⟩) =
        if binaryMajorityWord s ∈ D ∧ P (binaryMajorityWord s) then
          verifierAccept p (verificationTrials (tau (binaryMajorityWord s) D) H) w else 0 := by
    rw [verifierAccept_indicator]
    simp only [attemptOutcome]
    split_ifs <;> simp_all [acceptedWhen]
  by_cases hc : binaryMajorityWord s ∈ D ∧ P (binaryMajorityWord s)
  · rw [ite_eq_left hc]
    unfold expect
    apply Finset.sum_congr rfl
    intro w _
    rw [hpoint, ite_eq_left hc]
    rfl
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro w _
    rw [hpoint, ite_eq_right hc, mul_zero]

theorem word_proposal_correct_mass (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (hr : 1 ≤ Fintype.card ι) (x : ι → ZMod 2) :
    let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
    (9 / 10 : ℝ) ≤ ∑ s, wordObservationLaw p x n s * if binaryMajorityWord s = x then 1 else 0 := by
  let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
  have herr := wordObservationLaw_proposal_error p
    (fun i => by linarith [(hp i).1]) (fun i => (hp i).2) hr x
  have hpart :
      (∑ s, wordObservationLaw p x n s * if binaryMajorityWord s = x then 1 else 0) +
      (∑ s, wordObservationLaw p x n s * if binaryMajorityWord s ≠ x then 1 else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ s, wordObservationLaw p x n s := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : binaryMajorityWord s = x <;> simp [hs]
      _ = 1 := wordObservationLaw_sum p x n
  change (9 / 10 : ℝ) ≤ _
  linarith

/-- Each reached attempt accepts the actual truth with probability at least .9². -/
theorem attempt_correct_mass_ge {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (hr : 1 ≤ Fintype.card ι) (x : ι → ZMod 2) (hx : x ∈ D) :
    let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
    (81 / 100 : ℝ) ≤ ∑ u, attemptLaw F x n u *
      acceptedWhen (fun z => z = x) (attemptOutcome D p H n u) := by
  let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
  change (81 / 100 : ℝ) ≤ ∑ u : AttemptTape D H n, attemptLaw F x n u *
    acceptedWhen (fun z => z = x) (attemptOutcome D p H n u)
  rw [attempt_accepted_moment]
  have hpoint (s : ι → Fin n → Bool) :
      ((9 / 10 : ℝ) * if binaryMajorityWord s = x then 1 else 0) ≤
        if binaryMajorityWord s ∈ D ∧ binaryMajorityWord s = x then
          expect (trialLaw (F.q (binaryMajorityWord s)) p x (binaryMajorityWord s)
            (verificationTrials (tau (binaryMajorityWord s) D) H))
              (verifierAccept p (verificationTrials (tau (binaryMajorityWord s) D) H)) else 0 := by
    by_cases hs : binaryMajorityWord s = x
    · subst x
      simp only [hx, and_self, ite_true, mul_one]
      exact (F.guarantees _ hx).true_accept
    · simp only [hs, and_false, ite_false, mul_zero, le_refl]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (hpoint s)
      (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
        (fun i => by linarith [(hp i).2]) x n s))
  have hcorrect := word_proposal_correct_mass p hp hr x
  change (9 / 10 : ℝ) ≤ ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
    if binaryMajorityWord s = x then 1 else 0 at hcorrect
  have heq : (∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
      ((9 / 10 : ℝ) * if binaryMajorityWord s = x then 1 else 0)) =
      (9 / 10 : ℝ) * (∑ s, wordObservationLaw p x n s * if binaryMajorityWord s = x then 1 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [heq] at hsum
  calc
    (81 / 100 : ℝ) ≤ (9 / 10 : ℝ) *
        (∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
          if binaryMajorityWord s = x then 1 else 0) := by linarith
    _ ≤ _ := by
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      split_ifs <;> rfl

/-- False acceptance is charged even on attempts later followed by more retries. -/
theorem attempt_wrong_mass_le {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (hx : x ∈ D) (n : ℕ) :
    (∑ u, attemptLaw F x n u * acceptedWhen (fun z => z ≠ x) (attemptOutcome D p H n u)) ≤
      Real.exp (-(H : ℝ)) := by
  rw [attempt_accepted_moment]
  calc
    _ ≤ ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s * Real.exp (-(H : ℝ)) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _
        (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
          (fun i => by linarith [(hp i).2]) x n s)
      split_ifs with hs
      · exact (F.guarantees _ hs.1).false_accept x hx hs.2.symm
      · exact (Real.exp_pos _).le
    _ = _ := by rw [← Finset.sum_mul, wordObservationLaw_sum, one_mul]

theorem attempt_none_mass_le {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (hr : 1 ≤ Fintype.card ι) (x : ι → ZMod 2) (hx : x ∈ D) :
    let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
    (∑ u, attemptLaw F x n u * if attemptOutcome D p H n u = none then 1 else 0) ≤ (1 : ℝ) / 5 := by
  let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
  have hpoint (u : AttemptTape D H n) :
      (if attemptOutcome D p H n u = none then (1 : ℝ) else 0) +
        acceptedWhen (fun z => z = x) (attemptOutcome D p H n u) ≤ 1 := by
    cases attemptOutcome D p H n u <;> simp [acceptedWhen]
    split_ifs <;> norm_num
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (hpoint u) (attemptLaw_nonneg F hp x n u))
  simp only [mul_add, Finset.sum_add_distrib, mul_one, attemptLaw_sum F hp x n] at hsum
  have hcorrect := attempt_correct_mass_ge F hp hr x hx
  change _ ≤ (1 : ℝ) / 5
  linarith

end
end C2
end PaperMath
