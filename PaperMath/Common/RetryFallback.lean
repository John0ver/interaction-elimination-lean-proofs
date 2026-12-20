module

public import PaperMath.Common.CandidateTrials

/-! Fresh finite attempts, stopped at the first returned answer, followed by a
fresh fallback only when every attempt returns none. Truth occurs only in the
law and in the error predicate, never in the stopping or output rule. -/

@[expose] public section
namespace PaperMath
namespace RetryFallback
noncomputable section
open scoped Classical
open FiniteProductLaw
variable {α β γ : Type*} [Fintype α] [Fintype γ]

omit [Fintype α] [Fintype γ] in
/-- The actual first returned answer, or none when all attempts fail. -/
def retry (outcome : α → Option β) : (J : ℕ) → (Fin J → α) → Option β
  | 0, _ => none
  | J + 1, w => match outcome (w 0) with
      | none => retry outcome J (fun i => w i.succ)
      | some b => some b

omit [Fintype α] [Fintype γ] in
def result (outcome : α → Option β) (J : ℕ) (w : Fin J → α) (fallback : β) : β :=
  (retry outcome J w).getD fallback

omit [Fintype α] [Fintype γ] in
/-- Actual natural number of calls charged to the attempts reached. -/
def attemptCalls (outcome : α → Option β) (cost : α → ℕ) :
    (J : ℕ) → (Fin J → α) → ℕ
  | 0, _ => 0
  | J + 1, w => cost (w 0) + match outcome (w 0) with
      | none => attemptCalls outcome cost J (fun i => w i.succ)
      | some _ => 0

omit [Fintype α] [Fintype γ] in
def totalCalls (outcome : α → Option β) (cost : α → ℕ) (J : ℕ)
    (w : Fin J → α) (fallbackCost : ℕ) : ℕ :=
  attemptCalls outcome cost J w + if retry outcome J w = none then fallbackCost else 0

omit [Fintype γ] in
def failureMass (p : α → ℝ) (outcome : α → Option β) : ℝ :=
  ∑ x, p x * if outcome x = none then 1 else 0

omit [Fintype γ] in
def wrongSomeMass (p : α → ℝ) (outcome : α → Option β) (good : β → Prop) : ℝ :=
  ∑ x, p x * match outcome x with
    | none => 0
    | some b => if good b then 0 else 1

omit [Fintype α] [Fintype γ] in
theorem retry_eq_none_iff (outcome : α → Option β) (J : ℕ) (w : Fin J → α) :
    retry outcome J w = none ↔ ∀ i, outcome (w i) = none := by
  induction J with
  | zero => simp [retry]
  | succ J ih =>
    cases hx : outcome (w 0) <;>
      simp [retry, hx, Fin.forall_fin_succ, ih]

omit [Fintype α] [Fintype γ] in
theorem attemptCalls_cast (outcome : α → Option β) (cost : α → ℕ)
    (J : ℕ) (w : Fin J → α) :
    (attemptCalls outcome cost J w : ℝ) =
      CandidateTrials.stoppedCost (fun x => (outcome x).isSome) (fun x => (cost x : ℝ)) J w := by
  induction J with
  | zero => simp [attemptCalls, CandidateTrials.stoppedCost]
  | succ J ih =>
    cases hx : outcome (w 0) <;>
      simp [attemptCalls, CandidateTrials.stoppedCost, hx, ih]

omit [Fintype α] [Fintype γ] in
theorem fallback_indicator (outcome : α → Option β) (J : ℕ) (w : Fin J → α) :
    (if retry outcome J w = none then (1 : ℝ) else 0) =
      CandidateTrials.acceptance (fun x => (outcome x).isSome) w := by
  induction J with
  | zero => simp [retry, CandidateTrials.acceptance]
  | succ J ih =>
    cases hx : outcome (w 0) <;>
      simp [retry, CandidateTrials.acceptance, Fin.prod_univ_succ,
        CandidateTrials.acceptIndicator, hx, ih, CandidateTrials.acceptance] at *

omit [Fintype γ] in
theorem failureMass_eq_acceptMass (p : α → ℝ) (outcome : α → Option β) :
    failureMass p outcome = CandidateTrials.acceptMass p (fun x => (outcome x).isSome) := by
  apply Finset.sum_congr rfl
  intro x hx
  cases h : outcome x <;> simp [CandidateTrials.acceptIndicator, h]

omit [Fintype γ] in
theorem failureMass_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (outcome : α → Option β) :
    0 ≤ failureMass p outcome := by
  rw [failureMass_eq_acceptMass]
  exact CandidateTrials.acceptMass_nonneg hp _

omit [Fintype γ] in
theorem failureMass_le_one {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (outcome : α → Option β) : failureMass p outcome ≤ 1 := by
  rw [failureMass_eq_acceptMass]
  exact CandidateTrials.acceptMass_le_one hp hs _

omit [Fintype γ] in
theorem wrongSomeMass_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (outcome : α → Option β) (good : β → Prop) : 0 ≤ wrongSomeMass p outcome good := by
  apply Finset.sum_nonneg
  intro x hx
  apply mul_nonneg (hp x)
  cases outcome x <;> dsimp <;> positivity

omit [Fintype γ] in
/-- The fallback event is exactly the product of the actual failure probabilities. -/
theorem fallback_probability (p : α → ℝ) (outcome : α → Option β) (J : ℕ) :
    expect p (fun w : Fin J → α => if retry outcome J w = none then 1 else 0) =
      failureMass p outcome ^ J := by
  simp_rw [fallback_indicator]
  rw [CandidateTrials.acceptance_probability, failureMass_eq_acceptMass]

omit [Fintype γ] in
theorem fallback_probability_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (outcome : α → Option β) (hfail : failureMass p outcome ≤ 1 / 5) (J : ℕ) :
    expect p (fun w : Fin J → α => if retry outcome J w = none then 1 else 0) ≤
      (1 / 5 : ℝ) ^ J := by
  rw [fallback_probability]
  exact pow_le_pow_left₀ (failureMass_nonneg hp outcome) hfail J

omit [Fintype γ] in
theorem expected_attemptCalls_succ {p : α → ℝ} (hs : ∑ x, p x = 1)
    (outcome : α → Option β) (cost : α → ℕ) (J : ℕ) :
    expect p (fun w : Fin (J + 1) → α => (attemptCalls outcome cost (J + 1) w : ℝ)) =
      (∑ x, p x * (cost x : ℝ)) + failureMass p outcome *
        expect p (fun w : Fin J → α => (attemptCalls outcome cost J w : ℝ)) := by
  simp_rw [attemptCalls_cast]
  rw [CandidateTrials.expect_stoppedCost_succ hs, failureMass_eq_acceptMass]

omit [Fintype γ] in
theorem expected_attemptCalls_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (outcome : α → Option β) (cost : α → ℕ)
    (hfail : failureMass p outcome ≤ 1 / 5) {A : ℝ}
    (hcost : (∑ x, p x * (cost x : ℝ)) ≤ A) (J : ℕ) :
    expect p (fun w : Fin J → α => (attemptCalls outcome cost J w : ℝ)) ≤ (5 / 4 : ℝ) * A := by
  have hA : 0 ≤ A := (Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (Nat.cast_nonneg _))).trans hcost
  have hf0 := failureMass_nonneg hp outcome
  induction J with
  | zero => simp [attemptCalls, expect_const hs]; positivity
  | succ J ih =>
    rw [expected_attemptCalls_succ hs]
    have hm := mul_le_mul_of_nonneg_left ih hf0
    have hf := mul_le_mul_of_nonneg_right hfail hA
    nlinarith

omit [Fintype γ] in
/-- The number of attempts reached is a natural-valued instance of the same stopping rule. -/
theorem expected_reached_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (outcome : α → Option β)
    (hfail : failureMass p outcome ≤ 1 / 5) (J : ℕ) :
    expect p (fun w : Fin J → α => (attemptCalls outcome (fun _ => 1) J w : ℝ)) ≤ 5 / 4 := by
  have hc : (∑ x, p x * ((1 : ℕ) : ℝ)) ≤ 1 := by simpa using hs.le
  simpa using expected_attemptCalls_le hp hs outcome (fun _ => 1) hfail hc J

omit [Fintype α] [Fintype γ] in
theorem attemptCalls_le_cap (outcome : α → Option β) {cost : α → ℕ} {cap : ℕ}
    (hcap : ∀ x, cost x ≤ cap) (J : ℕ) (w : Fin J → α) :
    attemptCalls outcome cost J w ≤ J * cap := by
  induction J with
  | zero => simp [attemptCalls]
  | succ J ih =>
    cases hx : outcome (w 0) <;> simp only [attemptCalls, hx]
    · simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (hcap (w 0)) (ih _)
    · simp only [Nat.add_zero]
      exact (hcap _).trans (by simpa using Nat.mul_le_mul_right cap (show 1 ≤ J + 1 by omega))

omit [Fintype α] [Fintype γ] in
theorem totalCalls_le_cap (outcome : α → Option β) {cost : α → ℕ} {cap fbCap : ℕ}
    (hcap : ∀ x, cost x ≤ cap) (J : ℕ) (w : Fin J → α)
    {fallbackCost : ℕ} (hfb : fallbackCost ≤ fbCap) :
    totalCalls outcome cost J w fallbackCost ≤ J * cap + fbCap := by
  unfold totalCalls
  exact Nat.add_le_add (attemptCalls_le_cap outcome hcap J w) (by split_ifs <;> omega)

omit [Fintype γ] in
theorem expected_risk_succ {p : α → ℝ} (hs : ∑ x, p x = 1)
    (outcome : α → Option β) (good : β → Prop) (fallback : β) (J : ℕ) :
    expect p (fun w : Fin (J + 1) → α =>
      if good (result outcome (J + 1) w fallback) then 0 else 1) =
      wrongSomeMass p outcome good + failureMass p outcome *
        expect p (fun w : Fin J → α => if good (result outcome J w fallback) then 0 else 1) := by
  rw [expect_succ]
  have hterm : ∀ x, expect p (fun w : Fin J → α =>
        if good (result outcome (J + 1) (Fin.cons x w) fallback) then 0 else 1) =
      (match outcome x with | none => 0 | some b => if good b then 0 else 1) +
        (if outcome x = none then 1 else 0) *
          expect p (fun w : Fin J → α => if good (result outcome J w fallback) then 0 else 1) := by
    intro x
    cases hx : outcome x with
    | none => simp [result, retry, hx]; rfl
    | some b => simp [result, retry, hx, expect_const hs]
  simp_rw [hterm]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
    wrongSomeMass, failureMass]

omit [Fintype γ] in
/-- The actual output risk before averaging the independent fallback experiment. -/
theorem expected_risk_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (outcome : α → Option β) (good : β → Prop)
    {ε : ℝ} (hwrong : wrongSomeMass p outcome good ≤ ε) (fallback : β) (J : ℕ) :
    expect p (fun w : Fin J → α => if good (result outcome J w fallback) then 0 else 1) ≤
      (J : ℝ) * ε + if good fallback then 0 else 1 := by
  have hε := (wrongSomeMass_nonneg hp outcome good).trans hwrong
  have hf0 := failureMass_nonneg hp outcome
  have hf1 := failureMass_le_one hp hs outcome
  induction J with
  | zero =>
    rw [expect_zero_length]
    by_cases h : good fallback <;> simp [result, retry, h]
  | succ J ih =>
    rw [expected_risk_succ hs]
    have hm := mul_le_mul_of_nonneg_left ih hf0
    have hn : 0 ≤ (J : ℝ) * ε + if good fallback then 0 else 1 := by positivity
    have hf := mul_le_mul_of_nonneg_right hf1 hn
    push_cast
    linarith

/-- Actual joint weight of the fresh attempt path and the independent fallback. -/
def jointWeight (p : α → ℝ) (q : γ → ℝ) {J : ℕ} (wy : (Fin J → α) × γ) : ℝ :=
  weight p wy.1 * q wy.2

/-- The same finite joint expectation, expressed as an iterated sum. -/
def jointExpect (p : α → ℝ) (q : γ → ℝ) {J : ℕ}
    (f : (Fin J → α) → γ → ℝ) : ℝ := ∑ y, q y * expect p (fun w => f w y)

omit [Fintype α] [Fintype γ] in
theorem jointWeight_nonneg {p : α → ℝ} {q : γ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) {J : ℕ} (wy : (Fin J → α) × γ) :
    0 ≤ jointWeight p q wy := mul_nonneg (weight_nonneg hp _) (hq _)

theorem jointWeight_sum {p : α → ℝ} {q : γ → ℝ}
    (hs : ∑ x, p x = 1) (hqs : ∑ y, q y = 1) (J : ℕ) :
    ∑ wy : (Fin J → α) × γ, jointWeight p q wy = 1 := by
  simp only [jointWeight, Fintype.sum_prod_type, ← Finset.mul_sum, hqs, mul_one, weight_sum hs]

theorem jointExpect_eq_sum (p : α → ℝ) (q : γ → ℝ) {J : ℕ}
    (f : (Fin J → α) → γ → ℝ) :
    jointExpect p q f = ∑ wy : (Fin J → α) × γ, jointWeight p q wy * f wy.1 wy.2 := by
  unfold jointExpect expect jointWeight
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro w hw
  ring

theorem joint_fallback_probability {p : α → ℝ} {q : γ → ℝ}
    (hqs : ∑ y, q y = 1) (outcome : α → Option β) (J : ℕ) :
    jointExpect p q (fun (w : Fin J → α) _ => if retry outcome J w = none then 1 else 0) =
      failureMass p outcome ^ J := by
  simp only [jointExpect, fallback_probability, ← Finset.sum_mul, hqs, one_mul]

theorem joint_risk_le {p : α → ℝ} {q : γ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : ∀ y, 0 ≤ q y) (hqs : ∑ y, q y = 1)
    (outcome : α → Option β) (good : β → Prop) (fallback : γ → β)
    {ε εfb : ℝ} (hwrong : wrongSomeMass p outcome good ≤ ε)
    (hfbwrong : (∑ y, q y * if good (fallback y) then 0 else 1) ≤ εfb) (J : ℕ) :
    jointExpect p q (fun (w : Fin J → α) y =>
      if good (result outcome J w (fallback y)) then 0 else 1) ≤ (J : ℝ) * ε + εfb := by
  calc
    _ ≤ ∑ y, q y * ((J : ℝ) * ε + if good (fallback y) then 0 else 1) := by
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left (expected_risk_le hp hs outcome good hwrong (fallback y) J) (hq y)
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hqs, one_mul]
      linarith

omit [Fintype α] [Fintype γ] in
theorem totalCalls_cast (outcome : α → Option β) (cost : α → ℕ)
    (J : ℕ) (w : Fin J → α) (fallbackCost : ℕ) :
    (totalCalls outcome cost J w fallbackCost : ℝ) = (attemptCalls outcome cost J w : ℝ) +
      (if retry outcome J w = none then 1 else 0) * (fallbackCost : ℝ) := by
  by_cases h : retry outcome J w = none <;> simp [totalCalls, h]

theorem joint_expected_calls {p : α → ℝ} {q : γ → ℝ}
    (hqs : ∑ y, q y = 1) (outcome : α → Option β) (cost : α → ℕ)
    (fallbackCost : γ → ℕ) (J : ℕ) :
    jointExpect p q (fun (w : Fin J → α) y => (totalCalls outcome cost J w (fallbackCost y) : ℝ)) =
      expect p (fun w : Fin J → α => (attemptCalls outcome cost J w : ℝ)) +
        failureMass p outcome ^ J * (∑ y, q y * (fallbackCost y : ℝ)) := by
  unfold jointExpect
  simp_rw [totalCalls_cast, expect_add, expect_mul_const, fallback_probability]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hqs, one_mul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  ring

theorem joint_expected_calls_le {p : α → ℝ} {q : γ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : ∀ y, 0 ≤ q y) (hqs : ∑ y, q y = 1)
    (outcome : α → Option β) (cost : α → ℕ) (fallbackCost : γ → ℕ)
    (hfail : failureMass p outcome ≤ 1 / 5) {A F : ℝ}
    (hattempt : (∑ x, p x * (cost x : ℝ)) ≤ A)
    (hfallback : (∑ y, q y * (fallbackCost y : ℝ)) ≤ F) (J : ℕ) :
    jointExpect p q (fun (w : Fin J → α) y => (totalCalls outcome cost J w (fallbackCost y) : ℝ)) ≤
      (5 / 4 : ℝ) * A + (1 / 5 : ℝ) ^ J * F := by
  rw [joint_expected_calls hqs]
  apply add_le_add (expected_attemptCalls_le hp hs outcome cost hfail hattempt J)
  have hf0 := failureMass_nonneg hp outcome
  have hfmean : 0 ≤ ∑ y, q y * (fallbackCost y : ℝ) :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hq y) (Nat.cast_nonneg _))
  exact mul_le_mul (pow_le_pow_left₀ hf0 hfail J) hfallback hfmean (by positivity)

/-- Combined finite retry/fallback bounds, ready for the actual C.2 experiments. -/
theorem retry_fallback_bounds {p : α → ℝ} {q : γ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : ∀ y, 0 ≤ q y) (hqs : ∑ y, q y = 1)
    (outcome : α → Option β) (cost : α → ℕ) (good : β → Prop)
    (fallback : γ → β) (fallbackCost : γ → ℕ)
    (hfail : failureMass p outcome ≤ 1 / 5) {ε εfb A F : ℝ}
    (hwrong : wrongSomeMass p outcome good ≤ ε)
    (hattempt : (∑ x, p x * (cost x : ℝ)) ≤ A)
    (hfbwrong : (∑ y, q y * if good (fallback y) then 0 else 1) ≤ εfb)
    (hfallback : (∑ y, q y * (fallbackCost y : ℝ)) ≤ F) (J : ℕ) :
    jointExpect p q (fun (w : Fin J → α) _ => if retry outcome J w = none then 1 else 0) ≤
        (1 / 5 : ℝ) ^ J ∧
      expect p (fun w : Fin J → α => (attemptCalls outcome (fun _ => 1) J w : ℝ)) ≤ 5 / 4 ∧
      jointExpect p q (fun (w : Fin J → α) y =>
        if good (result outcome J w (fallback y)) then 0 else 1) ≤ (J : ℝ) * ε + εfb ∧
      jointExpect p q (fun (w : Fin J → α) y => (totalCalls outcome cost J w (fallbackCost y) : ℝ)) ≤
        (5 / 4 : ℝ) * A + (1 / 5 : ℝ) ^ J * F := by
  refine ⟨?_, expected_reached_le hp hs outcome hfail J,
    joint_risk_le hp hs hq hqs outcome good fallback hwrong hfbwrong J,
    joint_expected_calls_le hp hs hq hqs outcome cost fallbackCost hfail hattempt hfallback J⟩
  rw [joint_fallback_probability hqs]
  exact pow_le_pow_left₀ (failureMass_nonneg hp outcome) hfail J

end
end RetryFallback
end PaperMath
