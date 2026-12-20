module

public import PaperMath.Common.FixedVerification

/-! L.6. Condition on the adjusted majority proposal and then use a fresh C.1 experiment at the common certificate mass. Include false proposals in the expected observation count. -/
@[expose] public section
namespace PaperMath.FixedMass
noncomputable section
open scoped Classical
open C2 (acceptedWhen)
open CandidateVerifier BSC FiniteProductLaw
variable {ι : Type*} [Fintype ι] {T : ℝ} (adjust : (ι → ZMod 2) → (ι → ZMod 2))

/-- A proposal observation tape and a fresh verification tape for its proposed
root. Tapes assigned to rejected outside-D proposals are never read or charged. -/
abbrev Visit (ι : Type*) (T : ℝ) (H n : ℕ) :=
  Σ _s : ι → Fin n → Bool, Check ι T H

def visitLaw {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (x : ι → ZMod 2) (n : ℕ) (u : Visit ι T H n) : ℝ :=
  FiniteKernelLaw.weight (wordObservationLaw p x n)
    (fun s => verificationLaw F x (adjust (binaryMajorityWord s))) u

def visitOutcome (D : Set (ι → ZMod 2)) (p : ι → ℝ) (T : ℝ) (H n : ℕ)
    (u : Visit ι T H n) : Option (ι → ZMod 2) :=
  if adjust (binaryMajorityWord u.1) ∈ D ∧
      (∀ i, trialReject p (verificationTrials T H) (u.2 i) = false)
    then some (adjust (binaryMajorityWord u.1)) else none

def visitCalls (D : Set (ι → ZMod 2)) (p : ι → ℝ) (T : ℝ) (H n : ℕ)
    (u : Visit ι T H n) : ℕ :=
  Fintype.card ι * n + if adjust (binaryMajorityWord u.1) ∈ D then
    callCount p (verificationTrials T H)
      (verificationTrials T H) u.2 else 0

theorem visitLaw_nonneg {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n : ℕ) (u : Visit ι T H n) : 0 ≤ visitLaw adjust F x n u :=
  FiniteKernelLaw.weight_nonneg
    (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
      (fun i => by linarith [(hp i).2]) x n)
    (fun s w => verificationLaw_nonneg F hp x (adjust (binaryMajorityWord s)) w) u

theorem visitLaw_sum {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n : ℕ) : ∑ u, visitLaw adjust F x n u = 1 :=
  FiniteKernelLaw.weight_sum (wordObservationLaw_sum p x n)
    (fun s => verificationLaw_sum F hp x (adjust (binaryMajorityWord s)))

/-- Exact mixture formula for any property of the first attempt's accepted root. -/
theorem visit_accepted_moment {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (x : ι → ZMod 2) (n : ℕ) (P : (ι → ZMod 2) → Prop) :
    (∑ u, visitLaw adjust F x n u * acceptedWhen P (visitOutcome adjust D p T H n u)) =
      ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
        if adjust (binaryMajorityWord s) ∈ D ∧ P (adjust (binaryMajorityWord s)) then
          expect (trialLaw (F.q (adjust (binaryMajorityWord s))) p x (adjust (binaryMajorityWord s))
            (verificationTrials T H))
              (verifierAccept p (verificationTrials T H)) else 0 := by
  change (∑ u : Visit ι T H n, FiniteKernelLaw.weight (wordObservationLaw p x n)
    (fun s => verificationLaw F x (adjust (binaryMajorityWord s))) u *
      acceptedWhen P (visitOutcome adjust D p T H n u)) = _
  rw [FiniteKernelLaw.expect_sigma]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  have hpoint (w : Check ι T H) :
      acceptedWhen P (visitOutcome adjust D p T H n ⟨s, w⟩) =
        if adjust (binaryMajorityWord s) ∈ D ∧ P (adjust (binaryMajorityWord s)) then
          verifierAccept p (verificationTrials T H) w else 0 := by
    rw [verifierAccept_indicator]
    simp only [visitOutcome]
    split_ifs <;> simp_all [acceptedWhen]
  by_cases hc : adjust (binaryMajorityWord s) ∈ D ∧ P (adjust (binaryMajorityWord s))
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

theorem visit_correct_mass_ge {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (n : ℕ) (x : ι → ZMod 2) (hx : x ∈ D)
    (hcorrect : 3/4 ≤ ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
      if adjust (binaryMajorityWord s) = x then 1 else 0) :
    (27 / 40 : ℝ) ≤ ∑ u, visitLaw adjust F x n u *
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
    (27 / 40 : ℝ) ≤ (9 / 10 : ℝ) *
        (∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
          if adjust (binaryMajorityWord s) = x then 1 else 0) := by linarith
    _ ≤ _ := by
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      split_ifs <;> rfl

/-- False acceptance is charged even on attempts later followed by more retries. -/
theorem visit_wrong_mass_le {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (hx : x ∈ D) (n : ℕ) :
    (∑ u, visitLaw adjust F x n u * acceptedWhen (fun z => z ≠ x) (visitOutcome adjust D p T H n u)) ≤
      Real.exp (-(H : ℝ)) := by
  rw [visit_accepted_moment]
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

theorem visit_none_mass_le {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (n : ℕ) (x : ι → ZMod 2) (hx : x ∈ D)
    (hcorrect : 3/4 ≤ ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
      if adjust (binaryMajorityWord s) = x then 1 else 0) :
    (∑ u, visitLaw adjust F x n u * if visitOutcome adjust D p T H n u = none then 1 else 0) ≤ (1 : ℝ) / 3 := by
  have hpoint (u : Visit ι T H n) :
      (if visitOutcome adjust D p T H n u = none then (1 : ℝ) else 0) +
        acceptedWhen (fun z => z = x) (visitOutcome adjust D p T H n u) ≤ 1 := by
    cases visitOutcome adjust D p T H n u <;> simp [acceptedWhen]
    split_ifs <;> norm_num
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (hpoint u) (visitLaw_nonneg adjust F hp x n u))
  simp only [mul_add, Finset.sum_add_distrib, mul_one, visitLaw_sum adjust F hp x n] at hsum
  have hgood := visit_correct_mass_ge adjust F hp n x hx hcorrect
  change _ ≤ (1 : ℝ) / 3
  linarith
/-- Exact expected call accounting for both accepted and rejected proposals. -/
theorem visit_calls_moment {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n : ℕ) :
    (∑ u, visitLaw adjust F x n u * (visitCalls adjust D p T H n u : ℝ)) =
      (Fintype.card ι : ℝ) * (n : ℝ) +
      ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
        if adjust (binaryMajorityWord s) ∈ D then
          expect (trialLaw (F.q (adjust (binaryMajorityWord s))) p x (adjust (binaryMajorityWord s))
            (verificationTrials T H))
              (verifierCalls p (verificationTrials T H)) else 0 := by
  change (∑ u : Visit ι T H n, FiniteKernelLaw.weight (wordObservationLaw p x n)
    (fun s => verificationLaw F x (adjust (binaryMajorityWord s))) u *
      (visitCalls adjust D p T H n u : ℝ)) = _
  rw [FiniteKernelLaw.expect_sigma]
  have hinner (s : ι → Fin n → Bool) :
      (∑ w, verificationLaw F x (adjust (binaryMajorityWord s)) w * (visitCalls adjust D p T H n ⟨s, w⟩ : ℝ)) =
      (Fintype.card ι : ℝ) * (n : ℝ) +
        if adjust (binaryMajorityWord s) ∈ D then
          expect (trialLaw (F.q (adjust (binaryMajorityWord s))) p x (adjust (binaryMajorityWord s))
            (verificationTrials T H))
              (verifierCalls p (verificationTrials T H)) else 0 := by
    by_cases hs : adjust (binaryMajorityWord s) ∈ D
    · simp only [visitCalls, hs, ite_true, Nat.cast_add, Nat.cast_mul, mul_add,
        Finset.sum_add_distrib]
      rw [← Finset.sum_mul, verificationLaw_sum F hp, one_mul]
      congr 1
      unfold expect
      apply Finset.sum_congr rfl
      intro w _
      rw [verifierCalls_eq_count]
      rfl
    · simp only [visitCalls, hs, ite_false, add_zero, Nat.cast_mul]
      rw [← Finset.sum_mul, verificationLaw_sum F hp, one_mul]
  simp_rw [hinner]
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_mul, wordObservationLaw_sum, one_mul]

theorem visit_expected_calls_le {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (hH : 1 ≤ H)
    (x : ι → ZMod 2) (n : ℕ) :
    (∑ u, visitLaw adjust F x n u * (visitCalls adjust D p T H n u : ℝ)) ≤
      (Fintype.card ι : ℝ) * (n : ℝ) + (3 * 2 ^ 28 : ℝ) * T * (H : ℝ) := by
  rw [visit_calls_moment adjust F hp]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ s : ι → Fin n → Bool, wordObservationLaw p x n s *
        ((3 * 2 ^ 28 : ℝ) * T * (H : ℝ)) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _
        (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
          (fun i => by linarith [(hp i).2]) x n s)
      split_ifs with hs
      · exact verification_expected_calls_le F hH x _ hs
      · have := zero_le_one.trans F.one_le
        positivity
    _ = _ := by rw [← Finset.sum_mul, wordObservationLaw_sum, one_mul]


end
end PaperMath.FixedMass
