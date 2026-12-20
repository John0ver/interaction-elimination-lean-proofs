module

public import PaperMath.Common.RetryFallback

/-! J.7. The risk also sums over the probabilities of actually
reaching the attempts. This avoids a logarithmic loss in the
verification height. -/
@[expose] public section
namespace PaperMath.RetryFallback
noncomputable section
open FiniteProductLaw
open scoped Classical
variable {α β γ : Type*} [Fintype α] [Fintype γ]

omit [Fintype γ] in
theorem geometric_attempts {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (outcome : α → Option β) (cost : α → ℕ)
    (hfail : failureMass p outcome ≤ 1 / 3) {A : ℝ}
    (hcost : (∑ x, p x * (cost x : ℝ)) ≤ A) (J : ℕ) :
    expect p (fun w : Fin J → α => (attemptCalls outcome cost J w : ℝ)) ≤ (3 / 2 : ℝ) * A := by
  have hA : 0 ≤ A := (Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (Nat.cast_nonneg _))).trans hcost
  have hf0 := failureMass_nonneg hp outcome
  induction J with
  | zero => simp [attemptCalls, expect_const hs]; positivity
  | succ J ih =>
    rw [expected_attemptCalls_succ hs]
    have hm := mul_le_mul_of_nonneg_left ih hf0
    have hf := mul_le_mul_of_nonneg_right hfail hA
    nlinarith

theorem appendix_J7 {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (outcome : α → Option β) (hf : failureMass p outcome ≤ 1/3) (J : ℕ) :
    expect p (fun w : Fin J → α => if retry outcome J w = none then 1 else 0) ≤ (1/3:ℝ)^J ∧
    expect p (fun w : Fin J → α => (attemptCalls outcome (fun _ => 1) J w:ℝ)) ≤ 3/2 := by
  rw [fallback_probability]
  refine ⟨pow_le_pow_left₀ (failureMass_nonneg hp outcome) hf J,?_⟩
  simpa using geometric_attempts hp hs outcome (fun _ => 1) hf
    (A := 1) (by simpa using hs.le) J

theorem geometric_error {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (outcome : α → Option β) (good : β → Prop)
    (hf : failureMass p outcome ≤ 1/3)
    {ε : ℝ} (hwrong : wrongSomeMass p outcome good ≤ ε) (fallback : β) (J : ℕ) :
    expect p (fun w : Fin J → α => if good (result outcome J w fallback) then 0 else 1) ≤
      (3/2:ℝ)*ε + if good fallback then 0 else 1 := by
  have hε := (wrongSomeMass_nonneg hp outcome good).trans hwrong
  have hf0 := failureMass_nonneg hp outcome
  induction J with
  | zero =>
    rw [expect_zero_length]
    by_cases h : good fallback <;> simp [result,retry,h] <;> linarith
  | succ J ih =>
    rw [expected_risk_succ hs]
    have hm := mul_le_mul_of_nonneg_left ih hf0
    have hn : 0 ≤ (3/2 : ℝ)*ε + if good fallback then 0 else 1 := by positivity
    have ht := mul_le_mul_of_nonneg_right hf hn
    have hk : (0:ℝ) ≤ if good fallback then 0 else 1 := by positivity
    linarith only [hm,ht,hwrong,hk]

theorem geometric_risk {p : α → ℝ} {q : γ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : ∀ y, 0 ≤ q y) (hqs : ∑ y, q y = 1)
    (outcome : α → Option β) (good : β → Prop) (fallback : γ → β)
    (hf : failureMass p outcome ≤ 1/3)
    {ε εfb : ℝ} (hwrong : wrongSomeMass p outcome good ≤ ε)
    (hfbwrong : (∑ y, q y * if good (fallback y) then 0 else 1) ≤ εfb) (J : ℕ) :
    jointExpect p q (fun (w : Fin J → α) y =>
      if good (result outcome J w (fallback y)) then 0 else 1) ≤ (3 / 2 : ℝ) * ε + εfb := by
  calc
    _ ≤ ∑ y, q y * ((3 / 2 : ℝ) * ε + if good (fallback y) then 0 else 1) := by
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left (geometric_error hp hs outcome good hf hwrong (fallback y) J) (hq y)
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hqs, one_mul]
      linarith

theorem geometric_calls {p : α → ℝ} {q : γ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : ∀ y, 0 ≤ q y) (hqs : ∑ y, q y = 1)
    (outcome : α → Option β) (cost : α → ℕ) (fallbackCost : γ → ℕ)
    (hfail : failureMass p outcome ≤ 1 / 3) {A F : ℝ}
    (hattempt : (∑ x, p x * (cost x : ℝ)) ≤ A)
    (hfallback : (∑ y, q y * (fallbackCost y : ℝ)) ≤ F) (J : ℕ) :
    jointExpect p q (fun (w : Fin J → α) y => (totalCalls outcome cost J w (fallbackCost y) : ℝ)) ≤
      (3 / 2 : ℝ) * A + (1 / 3 : ℝ) ^ J * F := by
  rw [joint_expected_calls hqs]
  apply add_le_add (geometric_attempts hp hs outcome cost hfail hattempt J)
  have hf0 := failureMass_nonneg hp outcome
  have hfmean : 0 ≤ ∑ y, q y * (fallbackCost y : ℝ) :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hq y) (Nat.cast_nonneg _))
  exact mul_le_mul (pow_le_pow_left₀ hf0 hfail J) hfallback hfmean (by positivity)


end
end PaperMath.RetryFallback
