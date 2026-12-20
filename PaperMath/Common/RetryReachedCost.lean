module

public import PaperMath.Common.RetryReach

/-! J.7. Split the error event and the actual stopped cost using the same marginal probabilities of reaching the individual attempts. -/
@[expose] public section
namespace PaperMath.RetryFallback
noncomputable section
open scoped Classical
open FiniteProductLaw
variable {α β : Type*} [Fintype α] {p : α → ℝ}
  (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
  (a : α → Option β) (hf : failureMass p a ≤ 1/3) {J : ℕ}

open CandidateTrials

def wrongValue (good : β → Prop) : Option β → ℝ
  | none => 0
  | some b => if good b then 0 else 1

omit [Fintype α] in
theorem wrongValue_eq (good : β → Prop) (J : ℕ) (w : Fin J → α) :
    wrongValue good (retry a J w) =
      stoppedCost (fun x => (a x).isSome) (fun x => wrongValue good (a x)) J w := by
  induction J with
  | zero => rfl
  | succ J ih =>
    cases h : a (w 0) with
    | none =>
      simp only [retry,h,stoppedCost,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      change _ = 0 + _
      rw [zero_add]
      exact ih _
    | some b => simp [retry,h,stoppedCost]

include hs

theorem reached_reward (J : ℕ) (g : α → ℝ) :
    expect p (stoppedCost (fun x => (a x).isSome) g J) =
      (∑ i : Fin J, reachProb p a J i.val) * ∑ x, p x * g x := by
  simp only [reach_sum]
  induction J with
  | zero => simp [expect_zero_length,attemptCalls,stoppedCost]
  | succ J ih =>
    rw [expect_stoppedCost_succ hs,← failureMass_eq_acceptMass,ih,
      expected_attemptCalls_succ hs]
    simp only [Nat.cast_one,mul_one,hs]
    ring

theorem wrong_exact (good : β → Prop) (J : ℕ) :
    expect p (fun w : Fin J → α => wrongValue good (retry a J w)) =
      (∑ i : Fin J, reachProb p a J i.val) * wrongSomeMass p a good := by
  simp_rw [wrongValue_eq]
  rw [reached_reward hs]
  unfold wrongSomeMass
  congr 1

include hp hf in
theorem wrong_bound (good : β → Prop) {δ : ℝ}
    (hw : wrongSomeMass p a good ≤ δ/16) (J : ℕ) :
    expect p (fun w : Fin J → α => wrongValue good (retry a J w)) ≤ 3*δ/32 := by
  rw [wrong_exact hs]
  exact (mul_le_mul (reached_bounds hp hs a hf J).2.1 hw
    (wrongSomeMass_nonneg hp a good) (by norm_num)).trans_eq (by ring)

variable {γ : Type*} [Fintype γ] {q : γ → ℝ} (hq : ∑ y, q y = 1)

include hq in
theorem full_cost (cost : α → ℕ) (fallbackCost : γ → ℕ) (J : ℕ) :
    jointExpect p q (fun (w : Fin J → α) y => (totalCalls a cost J w (fallbackCost y) : ℝ)) =
      (∑ i : Fin J, reachProb p a J i.val) * (∑ x, p x * (cost x : ℝ)) +
      reachProb p a J J * ∑ y, q y * (fallbackCost y : ℝ) := by
  rw [joint_expected_calls hq,reach_probability hs a le_rfl]
  simp_rw [attemptCalls_cast]
  rw [reached_reward hs]

omit hs in
include hq in
theorem joint_reach (J i : ℕ) :
    (∑ u : (Fin J → α) × γ, jointWeight p q u * if reaches a i u.1 then 1 else 0) =
      reachProb p a J i := by
  rw [← jointExpect_eq_sum p q (fun (w : Fin J → α) _ => if reaches a i w then 1 else 0)]
  unfold jointExpect
  rw [← Finset.sum_mul,hq,one_mul]
  rfl

end
end PaperMath.RetryFallback
