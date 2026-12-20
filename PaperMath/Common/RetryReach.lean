module

public import PaperMath.Common.GeometricRetries

/-! J.7. Probabilities of reaching each individual attempt and the exact sum identity, under the same law as the stopped cost. -/
@[expose] public section
namespace PaperMath.RetryFallback
noncomputable section
open scoped Classical
open FiniteProductLaw
variable {α β : Type*} [Fintype α] {p : α → ℝ}
  (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
  (a : α → Option β) (hf : failureMass p a ≤ 1/3) {J : ℕ}

/-- Zero-based indexing. The event at i depends only on the i earlier attempts. -/
def reaches (i : ℕ) (w : Fin J → α) : Prop :=
  ∀ k : Fin J, k.val < i → a (w k) = none

def reachProb (p : α → ℝ) (a : α → Option β) (J i : ℕ) :=
  expect p (fun w : Fin J → α => if reaches a i w then 1 else 0)

omit [Fintype α] in
theorem reaches_succ (i : ℕ) (w : Fin (J+1) → α) :
    reaches a (i+1) w ↔ a (w 0) = none ∧ reaches a i (fun k : Fin J => w k.succ) := by
  simp [reaches,Fin.forall_fin_succ]

omit [Fintype α] in
theorem reaches_end (w : Fin J → α) : reaches a J w ↔ retry a J w = none := by
  rw [retry_eq_none_iff]
  exact ⟨fun h k => h k k.isLt,fun h k _ => h k⟩

include hs in
theorem reach_probability {i : ℕ} (hi : i ≤ J) :
    reachProb p a J i = failureMass p a ^ i := by
  induction i generalizing J with
  | zero =>
    simpa [reachProb,reaches] using expect_const hs J 1
  | succ i ih =>
    cases J with
    | zero => omega
    | succ J =>
      rw [reachProb,expect_succ,pow_succ',failureMass,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_assoc]
      by_cases hx : a x = none
      · simp only [reaches_succ,Fin.cons_zero,Fin.cons_succ,hx,true_and,↓reduceIte,one_mul]
        exact congrArg (p x * ·) (ih (show i ≤ J by omega))
      · simp [reaches_succ,hx,expect_const hs]

omit [Fintype α] in
theorem stopped_sum (cost : α → ℕ) (J : ℕ) (w : Fin J → α) :
    attemptCalls a cost J w =
      ∑ i : Fin J, if reaches a i.val w then cost (w i) else 0 := by
  induction J with
  | zero => simp [attemptCalls]
  | succ J ih =>
    have h0 : reaches a 0 w := fun k hk => False.elim (by omega)
    rw [attemptCalls,Fin.sum_univ_succ,Fin.val_zero,ite_eq_left h0]
    cases hx : a (w 0) with
    | none =>
      simp only [Fin.val_succ,reaches_succ,hx,true_and]
      rw [ih]
    | some b => simp [reaches_succ,hx]

theorem reach_sum (J : ℕ) :
    (∑ i : Fin J, reachProb p a J i.val) =
      expect p (fun w : Fin J → α => (attemptCalls a (fun _ => 1) J w : ℝ)) := by
  simp only [reachProb,expect,stopped_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,Finset.mul_sum]
  rw [Finset.sum_comm]

include hs hp hf in
theorem reached_bounds (J : ℕ) :
    (∀ i : Fin J, reachProb p a J i.val ≤ (1/3:ℝ)^i.val) ∧
    (∑ i : Fin J, reachProb p a J i.val) ≤ 3/2 ∧
    reachProb p a J J ≤ (1/3:ℝ)^J := by
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [reach_probability hs a i.isLt.le]
    exact pow_le_pow_left₀ (failureMass_nonneg hp a) hf _
  · rw [reach_sum (p := p) a J]
    exact (appendix_J7 hp hs a hf J).2
  · rw [reach_probability hs a le_rfl]
    exact pow_le_pow_left₀ (failureMass_nonneg hp a) hf _

end
end PaperMath.RetryFallback
