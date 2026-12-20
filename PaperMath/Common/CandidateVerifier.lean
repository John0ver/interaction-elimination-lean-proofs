module

public import PaperMath.Common.FiniteBSCStopping
public import PaperMath.Common.CandidateTrials
public import PaperMath.Common.CertificateSampling

/-! The actual coordinate-sampling, capped-BSC candidate verifier in Lemma C.1. -/

@[expose] public section
namespace PaperMath
namespace CandidateVerifier
noncomputable section
open scoped Classical
open FiniteProductLaw FiniteStopping CandidateTrials BSC

variable {ι : Type*} [Fintype ι]

abbrev Trial (ι : Type*) (T : ℕ) := ι × (Fin (bitTestCap T) → Bool)

def responseLaw (p : ι → ℝ) (x z : ι → ZMod 2) (i : ι) : Bool → ℝ :=
  if x i = z i then matchingWeight (p i) else oppositeWeight (p i)

def pathLaw (p : ι → ℝ) (x z : ι → ZMod 2) (T : ℕ) (i : ι)
    (ω : Fin (bitTestCap T) → Bool) : ℝ := weight (responseLaw p x z i) ω

def trialLaw (q p : ι → ℝ) (x z : ι → ZMod 2) (T : ℕ) : Trial ι T → ℝ :=
  mixtureWeight q (pathLaw p x z T)

def coordinateOpposite (x z : ι → ZMod 2) (i : ι) : Bool := decide (x i ≠ z i)

def trialOpposite (x z : ι → ZMod 2) (T : ℕ) (u : Trial ι T) : Bool :=
  coordinateOpposite x z u.1

def trialReject (p : ι → ℝ) (T : ℕ) (u : Trial ι T) : Bool :=
  decide (Real.log (10 * (T : ℝ)) ≤ stoppedValue (step (p u.1))
    (Real.log (10 * (T : ℝ))) (Real.log 16) (bitTestCap T) u.2 0)

def trialCalls (p : ι → ℝ) (T : ℕ) (u : Trial ι T) : ℝ :=
  stoppedDuration (step (p u.1)) (Real.log (10 * (T : ℝ))) (Real.log 16) (bitTestCap T) u.2 0

/-- Acceptance and total calls are those of the actual first-rejection procedure. -/
def verifierAccept (p : ι → ℝ) (T : ℕ) : (Fin T → Trial ι T) → ℝ :=
  acceptance (trialReject p T)

def verifierCalls (p : ι → ℝ) (T : ℕ) : (Fin T → Trial ι T) → ℝ :=
  stoppedCost (trialReject p T) (trialCalls p T) T

omit [Fintype ι] in
theorem responseLaw_nonneg (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) (i : ι) : ∀ b, 0 ≤ responseLaw p x z i b := by
  have hw := response_weights (by linarith [(hp i).1] : 0 ≤ p i)
    (by linarith [(hp i).2] : p i ≤ 1)
  intro b
  unfold responseLaw
  split <;> [exact hw.1 b; exact hw.2.2.1 b]

omit [Fintype ι] in
theorem responseLaw_sum (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) (i : ι) : ∑ b, responseLaw p x z i b = 1 := by
  have hw := response_weights (by linarith [(hp i).1] : 0 ≤ p i)
    (by linarith [(hp i).2] : p i ≤ 1)
  unfold responseLaw
  split <;> [exact hw.2.1; exact hw.2.2.2]

omit [Fintype ι] in
theorem pathLaw_nonneg (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) (T : ℕ) (i : ι) : ∀ ω, 0 ≤ pathLaw p x z T i ω :=
  weight_nonneg (responseLaw_nonneg p hp x z i)

omit [Fintype ι] in
theorem pathLaw_sum (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) (T : ℕ) (i : ι) : ∑ ω, pathLaw p x z T i ω = 1 :=
  weight_sum (responseLaw_sum p hp x z i) _

omit [Fintype ι] in
theorem trialLaw_nonneg (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (x z : ι → ZMod 2) (T : ℕ) :
    ∀ u, 0 ≤ trialLaw q p x z T u :=
  mixtureWeight_nonneg hq (pathLaw_nonneg p hp x z T)

theorem trialLaw_sum (q p : ι → ℝ) (hq : ∑ i, q i = 1)
    (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (x z : ι → ZMod 2) (T : ℕ) :
    ∑ u, trialLaw q p x z T u = 1 := mixtureWeight_sum hq (pathLaw_sum p hp x z T)

omit [Fintype ι] in
theorem coordinate_acceptMass (p : ι → ℝ) (x z : ι → ZMod 2) (T : ℕ) (i : ι) :
    acceptMass (pathLaw p x z T i) (fun ω => trialReject p T (i, ω)) =
      expect (responseLaw p x z i) (fun ω : Fin (bitTestCap T) → Bool =>
        if stoppedValue (step (p i)) (Real.log (10 * (T : ℝ))) (Real.log 16)
            (bitTestCap T) ω 0 < Real.log (10 * (T : ℝ)) then (1 : ℝ) else 0) := by
  unfold acceptMass pathLaw expect
  apply Finset.sum_congr rfl
  intro ω hω
  congr 1
  simp only [acceptIndicator, trialReject]
  split_ifs <;> simp_all

theorem trial_oppositeMass (q p : ι → ℝ)
    (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (x z : ι → ZMod 2) (T : ℕ) :
    oppositeMass (trialLaw q p x z T) (trialOpposite x z T) =
      ∑ i ∈ differingCoordinates z x, q i := by
  change oppositeMass (mixtureWeight q (pathLaw p x z T))
    (fun u => coordinateOpposite x z u.1) = _
  rw [mixture_oppositeMass q _ (pathLaw_sum p hp x z T)]
  simp [oppositeMass, oppositeIndicator, coordinateOpposite, differingCoordinates,
    Finset.sum_filter, ne_comm]

theorem trial_opposite_survival_le (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (x z : ι → ZMod 2) (T : ℕ) (hT : 1 ≤ T) :
    oppositeSurvivalMass (trialLaw q p x z T) (trialOpposite x z T) (trialReject p T) ≤
      oppositeMass (trialLaw q p x z T) (trialOpposite x z T) / 8 := by
  apply mixture_opposite_survival_le hq (pathLaw_sum p hp x z T)
  intro i hi
  have hne : x i ≠ z i := by simpa [coordinateOpposite] using hi
  rw [coordinate_acceptMass, responseLaw, ite_eq_right hne]
  exact opposite_bitTest_match_le (hp i).1 (hp i).2 T hT

theorem true_trial_acceptance_ge (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (z : ι → ZMod 2) (T : ℕ) (hT : 1 ≤ T) :
    1 - 1 / (10 * (T : ℝ)) ≤ acceptMass (trialLaw q p z z T) (trialReject p T) := by
  rw [trialLaw, mixture_acceptMass]
  calc
    _ = ∑ i, q i * (1 - 1 / (10 * (T : ℝ))) := by rw [← Finset.sum_mul, hqs, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hq i)
      rw [coordinate_acceptMass, responseLaw, ite_eq_left rfl]
      exact matching_bitTest_match_ge (hp i).1 (hp i).2 T hT

theorem trial_mean_cost_le (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) (T : ℕ) (hT : 1 ≤ T) :
    (∑ u, trialLaw q p x z T u * trialCalls p T u) ≤
      8 * (Real.log 16 + Real.log 7) +
        (8 * (Real.log (10 * (T : ℝ)) + Real.log 7)) *
          oppositeMass (trialLaw q p x z T) (trialOpposite x z T) := by
  apply mixture_mean_cost_le hq hqs (pathLaw_sum p hp x z T)
  · positivity
  · intro i
    change expect (responseLaw p x z i) (fun ω : Fin (bitTestCap T) → Bool =>
      (stoppedDuration (step (p i)) (Real.log (10 * (T : ℝ))) (Real.log 16)
        (bitTestCap T) ω 0 : ℝ)) ≤ _
    by_cases heq : x i = z i
    · simp only [responseLaw, heq, ite_true, coordinateOpposite, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ite_false]
      exact matching_bitTest_expected_calls_le (hp i).1 (hp i).2 T hT
    · simp only [responseLaw, heq, ite_false, coordinateOpposite, ne_eq, not_false_eq_true,
        decide_true, ite_true]
      exact opposite_bitTest_expected_calls_le (hp i).1 (hp i).2 T hT

theorem verifier_true_acceptance_ge (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (z : ι → ZMod 2) (T : ℕ) (hT : 1 ≤ T) :
    (9 / 10 : ℝ) ≤ expect (trialLaw q p z z T) (verifierAccept p T) := by
  apply true_acceptance_ge (trialLaw_nonneg q p hq hp z z T)
    (trialLaw_sum q p hqs hp z z T) (trialReject p T) T hT
  linarith [true_trial_acceptance_ge q p hq hqs hp z T hT]

theorem verifier_expected_calls_le (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) (T : ℕ) (hT : 1 ≤ T) :
    expect (trialLaw q p x z T) (verifierCalls p T) ≤
      8 * (Real.log 16 + Real.log 7) * T +
        (8 * (Real.log (10 * (T : ℝ)) + Real.log 7)) * (8 / 7 : ℝ) := by
  apply expected_total_cost_le (trialLaw_nonneg q p hq hp x z T)
    (trialLaw_sum q p hqs hp x z T) (trialOpposite x z T) (trialReject p T) (trialCalls p T)
    (trial_opposite_survival_le q p hq hp x z T hT)
  · positivity
  · have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
    exact mul_nonneg (by norm_num)
      (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))
  · exact trial_mean_cost_le q p hq hqs hp x z T hT

omit [Fintype ι] in
theorem verifier_calls_cap (p : ι → ℝ) (T : ℕ) (w : Fin T → Trial ι T) :
    verifierCalls p T w ≤ (T : ℝ) * (bitTestCap T : ℝ) := by
  apply stoppedCost_le_cap
  · intro u
    change (stoppedDuration (step (p u.1)) (Real.log (10 * (T : ℝ)))
      (Real.log 16) (bitTestCap T) u.2 0 : ℝ) ≤ (bitTestCap T : ℝ)
    exact_mod_cast stoppedDuration_le (step (p u.1)) (Real.log (10 * (T : ℝ)))
      (Real.log 16) (bitTestCap T) u.2 0
  · exact Nat.cast_nonneg _

/-- An explicit natural-valued count for every realized path of the verifier. -/
def callCount (p : ι → ℝ) (T : ℕ) : (n : ℕ) → (Fin n → Trial ι T) → ℕ
  | 0, _ => 0
  | n + 1, w =>
      stoppedDuration (step (p (w 0).1)) (Real.log (10 * (T : ℝ))) (Real.log 16)
        (bitTestCap T) (w 0).2 0 +
      if trialReject p T (w 0) then 0 else callCount p T n (Fin.tail w)

omit [Fintype ι] in
theorem callCount_cast (p : ι → ℝ) (T n : ℕ) (w : Fin n → Trial ι T) :
    (callCount p T n w : ℝ) = stoppedCost (trialReject p T) (trialCalls p T) n w := by
  induction n with
  | zero => simp [callCount, stoppedCost]
  | succ n ih =>
    cases hr : trialReject p T (w 0) <;>
      simp only [callCount, stoppedCost, hr, Bool.false_eq_true, ite_false, ite_true,
        Nat.cast_add, add_zero, trialCalls, ih, Fin.tail_def]

omit [Fintype ι] in
theorem verifierCalls_eq_count (p : ι → ℝ) (T : ℕ) (w : Fin T → Trial ι T) :
    verifierCalls p T w = (callCount p T T w : ℝ) := (callCount_cast p T T w).symm

theorem verifier_false_acceptance_le (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) {t H : ℝ} (ht : 1 ≤ t) (hH : 1 ≤ H)
    (hselect : 1 / (2 * t) ≤ ∑ i ∈ differingCoordinates z x, q i) :
    let T := Nat.ceil (4 * t * H)
    expect (trialLaw q p x z T) (verifierAccept p T) ≤ Real.exp (-H) := by
  let T := Nat.ceil (4 * t * H)
  have hTpos : (0 : ℝ) < T :=
    lt_of_lt_of_le (by positivity) (Nat.le_ceil (4 * t * H))
  have hT : 1 ≤ T := by exact_mod_cast hTpos
  apply false_acceptance_le (trialLaw_nonneg q p hq hp x z T)
    (trialLaw_sum q p hqs hp x z T) (trialOpposite x z T) (trialReject p T) ht (by linarith)
  · rwa [trial_oppositeMass q p hp x z T]
  · exact trial_opposite_survival_le q p hq hp x z T hT

omit [Fintype ι] in
/-- The acceptance function is exactly the indicator of all tests declaring a match. -/
theorem verifierAccept_indicator (p : ι → ℝ) (T : ℕ) (w : Fin T → Trial ι T) :
    verifierAccept p T w = if ∀ i, trialReject p T (w i) = false then (1 : ℝ) else 0 := by
  by_cases h : ∀ i, trialReject p T (w i) = false
  · simp [verifierAccept, acceptance, acceptIndicator, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have htrue : trialReject p T (w i) = true := Bool.eq_true_of_not_eq_false hi
    have hz : (∏ j : Fin T, acceptIndicator (trialReject p T) (w j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [acceptIndicator, htrue])
    simpa only [verifierAccept, acceptance, h, ite_false] using hz

end
end CandidateVerifier
end PaperMath
