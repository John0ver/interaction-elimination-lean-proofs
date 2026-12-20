module

public import PaperMath.Common.BSCNumerics
public import PaperMath.Common.FiniteProductLaw
public import PaperMath.Common.BSCFiniteTail

/-! Bounded first-crossing tests on actual finite response paths. -/

@[expose] public section
namespace PaperMath
namespace FiniteStopping
noncomputable section
open scoped Classical

variable {α : Type*}

/-- The interval in which a sequential test continues observing. -/
def continues (A B z : ℝ) : Prop := -B < z ∧ z < A

/-- Value at the first threshold crossing, with an explicit finite cap. -/
def stoppedValue (f : α → ℝ) (A B : ℝ) : (N : ℕ) → (Fin N → α) → ℝ → ℝ
  | 0, _, z => z
  | N + 1, ω, z => if continues A B z then
      stoppedValue f A B N (Fin.tail ω) (z + f (ω 0)) else z

/-- Number of observations made by the same first-crossing test. -/
def stoppedDuration (f : α → ℝ) (A B : ℝ) : (N : ℕ) → (Fin N → α) → ℝ → ℕ
  | 0, _, _ => 0
  | N + 1, ω, z => if continues A B z then
      1 + stoppedDuration f A B N (Fin.tail ω) (z + f (ω 0)) else 0

theorem stoppedDuration_le (f : α → ℝ) (A B : ℝ) (N : ℕ) (ω : Fin N → α) (z : ℝ) :
    stoppedDuration f A B N ω z ≤ N := by
  induction N generalizing z with
  | zero => rfl
  | succ N ih =>
    simp only [stoppedDuration]
    split
    · have h := ih (Fin.tail ω) (z + f (ω 0))
      omega
    · omega

/-- An early stop is an actual threshold crossing, not an extra stopping rule. -/
theorem stoppedValue_crosses_of_early (f : α → ℝ) (A B : ℝ)
    (N : ℕ) (ω : Fin N → α) (z : ℝ)
    (h : stoppedDuration f A B N ω z < N) :
    stoppedValue f A B N ω z ≤ -B ∨ A ≤ stoppedValue f A B N ω z := by
  induction N generalizing z with
  | zero => simp [stoppedDuration] at h
  | succ N ih =>
    by_cases hc : continues A B z
    · simp only [stoppedDuration, hc, ite_true] at h
      simpa only [stoppedValue, hc, ite_true] using
        ih (Fin.tail ω) (z + f (ω 0)) (by omega)
    · simp only [stoppedValue, hc, ite_false]
      simp only [continues, not_and_or, not_lt] at hc
      exact hc

/-- If the cap is reached, the stopped value is the full path sum. -/
theorem stoppedValue_eq_sum_of_cap (f : α → ℝ) (A B : ℝ)
    (N : ℕ) (ω : Fin N → α) (z : ℝ)
    (h : stoppedDuration f A B N ω z = N) :
    stoppedValue f A B N ω z = z + ∑ i : Fin N, f (ω i) := by
  induction N generalizing z with
  | zero => simp [stoppedValue]
  | succ N ih =>
    by_cases hc : continues A B z
    · simp only [stoppedDuration, hc, ite_true] at h
      rw [stoppedValue, ite_eq_left hc, ih (Fin.tail ω) (z + f (ω 0)) (by omega)]
      rw [Fin.sum_univ_succ]
      simp only [Fin.tail_def]
      ring
    · simp [stoppedDuration, hc] at h

/-- A match is caused by a lower crossing or by a low full sum at the cap. -/
theorem match_event_subset (f : α → ℝ) (A B : ℝ)
    (N : ℕ) (ω : Fin N → α) (z : ℝ)
    (h : stoppedValue f A B N ω z < A) :
    stoppedValue f A B N ω z ≤ -B ∨ z + ∑ i : Fin N, f (ω i) < A := by
  by_cases ht : stoppedDuration f A B N ω z < N
  · exact Or.inl ((stoppedValue_crosses_of_early f A B N ω z ht).resolve_right (not_le.mpr h))
  · have heq : stoppedDuration f A B N ω z = N :=
      le_antisymm (stoppedDuration_le f A B N ω z) (not_lt.mp ht)
    exact Or.inr (by rwa [← stoppedValue_eq_sum_of_cap f A B N ω z heq])

/-- One-step overshoot is the only possible excess at a bounded first crossing. -/
theorem stoppedValue_bounds (f : α → ℝ) (A B L : ℝ)
    (hf : ∀ b, -L ≤ f b ∧ f b ≤ L)
    (N : ℕ) (ω : Fin N → α) (z : ℝ) (hz : -B - L ≤ z ∧ z ≤ A + L) :
    -B - L ≤ stoppedValue f A B N ω z ∧ stoppedValue f A B N ω z ≤ A + L := by
  induction N generalizing z with
  | zero => exact hz
  | succ N ih =>
    by_cases hc : continues A B z
    · rw [stoppedValue, ite_eq_left hc]
      apply ih
      have hb := hf (ω 0)
      obtain ⟨hzlo, hzhi⟩ := hc
      constructor <;> linarith
    · simpa only [stoppedValue, hc, ite_false] using hz

open FiniteProductLaw
variable [Fintype α]

/-- Exact exponential conservation for the actual finite stopped path law. -/
theorem expect_exp_stoppedValue (p f : α → ℝ) (hs : ∑ b, p b = 1)
    (hexp : ∑ b, p b * Real.exp (f b) = 1) (A B : ℝ) (N : ℕ) (z : ℝ) :
    expect p (fun ω : Fin N → α => Real.exp (stoppedValue f A B N ω z)) = Real.exp z := by
  induction N generalizing z with
  | zero => rw [expect_zero_length]; rfl
  | succ N ih =>
    by_cases hc : continues A B z
    · rw [expect_succ]
      simp only [stoppedValue, hc, ite_true, Fin.cons_zero, Fin.tail_cons]
      simp_rw [ih, Real.exp_add]
      calc
        _ = Real.exp z * ∑ b, p b * Real.exp (f b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          ring
        _ = _ := by rw [hexp, mul_one]
    · simp only [stoppedValue, hc, ite_false]
      exact expect_const hs (N + 1) _

/-- Wald's identity from the true finite product law and the first-crossing recursion. -/
theorem expect_stoppedValue (p f : α → ℝ) (hs : ∑ b, p b = 1)
    (A B : ℝ) (N : ℕ) (z : ℝ) :
    expect p (fun ω : Fin N → α => stoppedValue f A B N ω z) =
      z + (∑ b, p b * f b) *
        expect p (fun ω : Fin N → α => (stoppedDuration f A B N ω z : ℝ)) := by
  induction N generalizing z with
  | zero => simp [expect_zero_length, stoppedValue, stoppedDuration]
  | succ N ih =>
    by_cases hc : continues A B z
    · rw [expect_succ, expect_succ]
      simp only [stoppedValue, stoppedDuration, hc, ite_true, Fin.cons_zero, Fin.tail_cons,
        Nat.cast_add, Nat.cast_one]
      simp_rw [ih, expect_add, expect_const hs]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, mul_one]
      have hfactor :
          (∑ b, p b * ((∑ c, p c * f c) *
            expect p (fun ω : Fin N → α => (stoppedDuration f A B N ω (z + f b) : ℝ)))) =
          (∑ c, p c * f c) *
            ∑ b, p b * expect p (fun ω : Fin N → α => (stoppedDuration f A B N ω (z + f b) : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        ring
      rw [hfactor]
      ring
    · simp only [stoppedValue, stoppedDuration, hc, ite_false, Nat.cast_zero]
      rw [expect_const hs, expect_const hs]
      ring

theorem expect_exp_neg_stoppedValue (p f : α → ℝ) (hs : ∑ b, p b = 1)
    (hexp : ∑ b, p b * Real.exp (-f b) = 1) (A B : ℝ) (N : ℕ) (z : ℝ) :
    expect p (fun ω : Fin N → α => Real.exp (-stoppedValue f A B N ω z)) = Real.exp (-z) := by
  induction N generalizing z with
  | zero => rw [expect_zero_length]; rfl
  | succ N ih =>
    by_cases hc : continues A B z
    · rw [expect_succ]
      simp only [stoppedValue, hc, ite_true, Fin.cons_zero, Fin.tail_cons]
      simp_rw [ih, neg_add, Real.exp_add]
      calc
        _ = Real.exp (-z) * ∑ b, p b * Real.exp (-f b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          ring
        _ = _ := by rw [hexp, mul_one]
    · simp only [stoppedValue, hc, ite_false]
      exact expect_const hs (N + 1) _

/-- A finite-space exponential Markov inequality, with no probability bound assumed. -/
theorem exponential_event_bound (p : α → ℝ) (hp : ∀ b, 0 ≤ p b)
    {N : ℕ} (Z : (Fin N → α) → ℝ) (hZ : expect p (fun ω => Real.exp (Z ω)) = 1) (t : ℝ) :
    expect p (fun ω => if t ≤ Z ω then (1 : ℝ) else 0) ≤ Real.exp (-t) := by
  have hpoint (ω : Fin N → α) :
      Real.exp t * (if t ≤ Z ω then (1 : ℝ) else 0) ≤ Real.exp (Z ω) := by
    split_ifs with h
    · simpa only [mul_one] using Real.exp_le_exp.mpr h
    · simpa only [mul_zero] using (Real.exp_pos (Z ω)).le
  have h := expect_mono hp hpoint
  rw [expect_const_mul, hZ] at h
  rw [Real.exp_neg]
  simpa only [mul_one] using (le_inv_mul_iff₀ (Real.exp_pos t)).mpr h

theorem upper_crossing_probability_le (p f : α → ℝ) (hp : ∀ b, 0 ≤ p b)
    (hs : ∑ b, p b = 1) (hexp : ∑ b, p b * Real.exp (f b) = 1)
    (A B : ℝ) (N : ℕ) :
    expect p (fun ω : Fin N → α => if A ≤ stoppedValue f A B N ω 0 then (1 : ℝ) else 0) ≤
      Real.exp (-A) := by
  apply exponential_event_bound p hp
  simpa only [Real.exp_zero] using expect_exp_stoppedValue p f hs hexp A B N 0

theorem lower_crossing_probability_le (p f : α → ℝ) (hp : ∀ b, 0 ≤ p b)
    (hs : ∑ b, p b = 1) (hexp : ∑ b, p b * Real.exp (-f b) = 1)
    (A B : ℝ) (N : ℕ) :
    expect p (fun ω : Fin N → α => if stoppedValue f A B N ω 0 ≤ -B then (1 : ℝ) else 0) ≤
      Real.exp (-B) := by
  have h := exponential_event_bound p hp (fun ω : Fin N → α => -stoppedValue f A B N ω 0)
    (by simpa only [neg_zero, Real.exp_zero] using expect_exp_neg_stoppedValue p f hs hexp A B N 0) B
  simpa only [le_neg] using h

/-- The cap contributes the full-sum tail, while early matching is a lower crossing. -/
theorem match_probability_le (p f : α → ℝ) (hp : ∀ b, 0 ≤ p b)
    (hs : ∑ b, p b = 1) (hexp : ∑ b, p b * Real.exp (-f b) = 1)
    (A B : ℝ) (N : ℕ) :
    expect p (fun ω : Fin N → α => if stoppedValue f A B N ω 0 < A then (1 : ℝ) else 0) ≤
      Real.exp (-B) + expect p (fun ω : Fin N → α => if (∑ i, f (ω i)) < A then (1 : ℝ) else 0) := by
  have hpoint (ω : Fin N → α) :
      (if stoppedValue f A B N ω 0 < A then (1 : ℝ) else 0) ≤
      (if stoppedValue f A B N ω 0 ≤ -B then (1 : ℝ) else 0) +
        (if (∑ i, f (ω i)) < A then (1 : ℝ) else 0) := by
    by_cases hm : stoppedValue f A B N ω 0 < A
    · have he := match_event_subset f A B N ω 0 hm
      simp only [zero_add] at he
      rcases he with he | he <;> simp [hm, he] <;> split_ifs <;> norm_num
    · simp only [hm, ite_false]
      positivity
  have h := expect_mono hp hpoint
  rw [expect_add] at h
  exact h.trans (add_le_add (lower_crossing_probability_le p f hp hs hexp A B N) le_rfl)

end
end FiniteStopping

namespace BSC
noncomputable section
open scoped Classical
open FiniteProductLaw FiniteStopping

theorem matching_step_mean (p : ℝ) :
    (∑ b : Bool, matchingWeight p b * step p b) = matchingMean p := by
  simp [matchingWeight, matchingMean, add_comm]

theorem opposite_step_mean (p : ℝ) :
    (∑ b : Bool, oppositeWeight p b * step p b) = oppositeMean p := by
  simp [oppositeWeight, oppositeMean, add_comm]

theorem bitTest_overshoot {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) (ω : Fin N → Bool) :
    -B - Real.log 7 ≤ stoppedValue (step p) A B N ω 0 ∧
      stoppedValue (step p) A B N ω 0 ≤ A + Real.log 7 := by
  apply stoppedValue_bounds (step p) A B (Real.log 7) (step_bounds hp hp')
  have hlog : 0 ≤ Real.log (7 : ℝ) := Real.log_nonneg (by norm_num)
  constructor <;> linarith

/-- Equation (C.7), for the actual matching-bit product response law. -/
theorem matching_bitTest_duration_le {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) :
    expect (matchingWeight p) (fun ω : Fin N → Bool =>
      (stoppedDuration (step p) A B N ω 0 : ℝ)) ≤ 8 * (B + Real.log 7) := by
  obtain ⟨hw, hs, _, _⟩ := response_weights (by linarith : 0 ≤ p) (by linarith : p ≤ 1)
  have htime : 0 ≤ expect (matchingWeight p) (fun ω : Fin N → Bool =>
      (stoppedDuration (step p) A B N ω 0 : ℝ)) := expect_nonneg hw (fun _ => Nat.cast_nonneg _)
  have hlow := expect_mono hw (fun ω : Fin N → Bool => (bitTest_overshoot hp hp' A B hA hB N ω).1)
  rw [expect_const hs] at hlow
  have hW := expect_stoppedValue (matchingWeight p) (step p) hs A B N 0
  rw [zero_add, matching_step_mean] at hW
  rw [hW] at hlow
  have hμ := (drift_bounds hp hp').1.trans (drift_bounds hp hp').2.1.le
  have hmul := mul_le_mul_of_nonneg_right hμ htime
  nlinarith

/-- Equation (C.8), for the actual opposite-bit product response law. -/
theorem opposite_bitTest_duration_le {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) :
    expect (oppositeWeight p) (fun ω : Fin N → Bool =>
      (stoppedDuration (step p) A B N ω 0 : ℝ)) ≤ 8 * (A + Real.log 7) := by
  obtain ⟨_, _, hw, hs⟩ := response_weights (by linarith : 0 ≤ p) (by linarith : p ≤ 1)
  have htime : 0 ≤ expect (oppositeWeight p) (fun ω : Fin N → Bool =>
      (stoppedDuration (step p) A B N ω 0 : ℝ)) := expect_nonneg hw (fun _ => Nat.cast_nonneg _)
  have hhigh := expect_mono hw (fun ω : Fin N → Bool => (bitTest_overshoot hp hp' A B hA hB N ω).2)
  rw [expect_const hs] at hhigh
  have hW := expect_stoppedValue (oppositeWeight p) (step p) hs A B N 0
  rw [zero_add, opposite_step_mean] at hW
  rw [hW] at hhigh
  have hμ := (drift_bounds hp hp').2.2.2.le.trans (drift_bounds hp hp').2.2.1
  have hmul := mul_le_mul_of_nonneg_right hμ htime
  nlinarith

/-- A matching bit falsely declares a mismatch with probability at most exp(-A). -/
theorem matching_upper_crossing_le {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (A B : ℝ) (N : ℕ) :
    expect (matchingWeight p) (fun ω : Fin N → Bool =>
      if A ≤ stoppedValue (step p) A B N ω 0 then (1 : ℝ) else 0) ≤ Real.exp (-A) := by
  obtain ⟨hw, hs, _, _⟩ := response_weights (by linarith : 0 ≤ p) (by linarith : p ≤ 1)
  exact upper_crossing_probability_le (matchingWeight p) (step p) hw hs
    (likelihood_mean_one (by linarith : 0 < p) (by linarith : p < 1)).1 A B N

/-- An opposite bit hits the lower boundary with probability at most exp(-B). -/
theorem opposite_lower_crossing_le {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (A B : ℝ) (N : ℕ) :
    expect (oppositeWeight p) (fun ω : Fin N → Bool =>
      if stoppedValue (step p) A B N ω 0 ≤ -B then (1 : ℝ) else 0) ≤ Real.exp (-B) := by
  obtain ⟨_, _, hw, hs⟩ := response_weights (by linarith : 0 ≤ p) (by linarith : p ≤ 1)
  exact lower_crossing_probability_le (oppositeWeight p) (step p) hw hs
    (likelihood_mean_one (by linarith : 0 < p) (by linarith : p < 1)).2 A B N

theorem opposite_match_le_lower_and_tail {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (A B : ℝ) (N : ℕ) :
    expect (oppositeWeight p) (fun ω : Fin N → Bool =>
      if stoppedValue (step p) A B N ω 0 < A then (1 : ℝ) else 0) ≤
      Real.exp (-B) + expect (oppositeWeight p) (fun ω : Fin N → Bool =>
        if (∑ i, step p (ω i)) < A then (1 : ℝ) else 0) := by
  obtain ⟨_, _, hw, hs⟩ := response_weights (by linarith : 0 ≤ p) (by linarith : p ≤ 1)
  exact match_probability_le (oppositeWeight p) (step p) hw hs
    (likelihood_mean_one (by linarith : 0 < p) (by linarith : p < 1)).2 A B N

/-- The actual C.3 thresholds give the single-trial false-mismatch budget. -/
theorem matching_bitTest_falseMismatch_le {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (T : ℕ) (hT : 1 ≤ T) :
    expect (matchingWeight p) (fun ω : Fin (bitTestCap T) → Bool =>
      if Real.log (10 * (T : ℝ)) ≤
          stoppedValue (step p) (Real.log (10 * (T : ℝ))) (Real.log 16) (bitTestCap T) ω 0
        then (1 : ℝ) else 0) ≤ 1 / (10 * (T : ℝ)) := by
  have hpos : 0 < 10 * (T : ℝ) := by
    have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
    positivity
  have h := matching_upper_crossing_le hp hp' (Real.log (10 * (T : ℝ))) (Real.log 16) (bitTestCap T)
  simpa only [Real.exp_neg, Real.exp_log hpos, one_div] using h

/-- At an opposite bit, the actual capped test declares a match with probability at most 1/8. -/
theorem opposite_bitTest_match_le {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (T : ℕ) (hT : 1 ≤ T) :
    expect (oppositeWeight p) (fun ω : Fin (bitTestCap T) → Bool =>
      if stoppedValue (step p) (Real.log (10 * (T : ℝ))) (Real.log 16) (bitTestCap T) ω 0 <
          Real.log (10 * (T : ℝ)) then (1 : ℝ) else 0) ≤ 1 / 8 := by
  have h := opposite_match_le_lower_and_tail hp hp'
    (Real.log (10 * (T : ℝ))) (Real.log 16) (bitTestCap T)
  have ht := finite_opposite_tail p hp hp' T hT
  have he : Real.exp (-Real.log (16 : ℝ)) = 1 / 16 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [he] at h
  linarith

theorem matching_bitTest_match_ge {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (T : ℕ) (hT : 1 ≤ T) :
    1 - 1 / (10 * (T : ℝ)) ≤
      expect (matchingWeight p) (fun ω : Fin (bitTestCap T) → Bool =>
        if stoppedValue (step p) (Real.log (10 * (T : ℝ))) (Real.log 16) (bitTestCap T) ω 0 <
            Real.log (10 * (T : ℝ)) then (1 : ℝ) else 0) := by
  have hs := (response_weights (by linarith : 0 ≤ p) (by linarith : p ≤ 1)).2.1
  have hfalse := matching_bitTest_falseMismatch_le hp hp' T hT
  let Z := fun ω : Fin (bitTestCap T) → Bool =>
    stoppedValue (step p) (Real.log (10 * (T : ℝ))) (Real.log 16) (bitTestCap T) ω 0
  let A := Real.log (10 * (T : ℝ))
  have hcomp : expect (matchingWeight p) (fun ω => if Z ω < A then (1 : ℝ) else 0) +
      expect (matchingWeight p) (fun ω => if A ≤ Z ω then (1 : ℝ) else 0) = 1 := by
    rw [← expect_add]
    have heq : (fun ω => (if Z ω < A then (1 : ℝ) else 0) +
        (if A ≤ Z ω then (1 : ℝ) else 0)) = fun _ => (1 : ℝ) := by
      funext ω
      by_cases h : Z ω < A
      · simp [h, not_le.mpr h]
      · simp [h, le_of_not_gt h]
    rw [heq, expect_const hs]
  change 1 - 1 / (10 * (T : ℝ)) ≤
    expect (matchingWeight p) (fun ω => if Z ω < A then (1 : ℝ) else 0)
  change expect (matchingWeight p) (fun ω => if A ≤ Z ω then (1 : ℝ) else 0) ≤
    1 / (10 * (T : ℝ)) at hfalse
  linarith

theorem matching_bitTest_expected_calls_le {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (T : ℕ) (hT : 1 ≤ T) :
    expect (matchingWeight p) (fun ω : Fin (bitTestCap T) → Bool =>
      (stoppedDuration (step p) (Real.log (10 * (T : ℝ))) (Real.log 16)
        (bitTestCap T) ω 0 : ℝ)) ≤ 8 * (Real.log 16 + Real.log 7) := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact matching_bitTest_duration_le hp hp' _ _ (Real.log_nonneg (by linarith))
    (Real.log_nonneg (by norm_num)) _

theorem opposite_bitTest_expected_calls_le {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (T : ℕ) (hT : 1 ≤ T) :
    expect (oppositeWeight p) (fun ω : Fin (bitTestCap T) → Bool =>
      (stoppedDuration (step p) (Real.log (10 * (T : ℝ))) (Real.log 16)
        (bitTestCap T) ω 0 : ℝ)) ≤ 8 * (Real.log (10 * (T : ℝ)) + Real.log 7) := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact opposite_bitTest_duration_le hp hp' _ _ (Real.log_nonneg (by linarith))
    (Real.log_nonneg (by norm_num)) _

end
end BSC
end PaperMath
