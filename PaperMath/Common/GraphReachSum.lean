module

public import PaperMath.Common.GraphAttempts

/-! L.36. Exact prefix identities for both observation costs and a wrong accepted proposal before fallback. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
open FiniteProductLaw RetryFallback
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {α β : Type*} [Fintype α] {p : α → ℝ}

/-- Attempt number j+1 is reached when the first j visits all returned none. -/
def reach (p : α → ℝ) (Y : α → Option β) (j : ℕ) :=
  expect p (fun w : Fin j → α => if retry Y j w = none then 1 else 0)

theorem reach_series (p : α → ℝ) (Y : α → Option β) (J : ℕ) :
    (∑ j ∈ Finset.range (J+1), reach p Y j) =
      1 + failureMass p Y * ∑ j ∈ Finset.range J, reach p Y j := by
  simp only [reach,fallback_probability]
  rw [Finset.sum_range_succ',pow_zero,add_comm]
  simp only [pow_succ',Finset.mul_sum]

theorem attempt_cost_exact (hs : ∑ a, p a = 1) (Y : α → Option β) (C : α → ℕ) (J : ℕ) :
    expect p (fun w : Fin J → α => (attemptCalls Y C J w:ℝ)) =
      (∑ j ∈ Finset.range J, reach p Y j) * ∑ a, p a * (C a:ℝ) := by
  induction J with
  | zero => simp [attemptCalls,expect_const hs]
  | succ J ih =>
    rw [expected_attemptCalls_succ hs,ih,reach_series]
    ring

theorem prefix_risk (hs : ∑ a, p a = 1) (Y : α → Option β) (good : β → Prop) (x : β) (J : ℕ) :
    expect p (fun w : Fin J → α => if good (result Y J w x) then 0 else 1) =
      (∑ j ∈ Finset.range J, reach p Y j) * wrongSomeMass p Y good +
      reach p Y J * if good x then 0 else 1 := by
  induction J with
  | zero =>
    rw [expect_zero_length]
    by_cases h : good x <;> simp [result,retry,reach,fallback_probability,expect_const hs,h]
  | succ J ih =>
    rw [expected_risk_succ hs Y good x J,ih,reach_series]
    simp only [reach,fallback_probability,pow_succ]
    ring

theorem wrong_accept_exact (hs : ∑ a, p a = 1) (Y : α → Option β) (x : β) (J : ℕ) :
    expect p (fun w : Fin J → α =>
      if (fun z => z = x) (result Y J w x) then 0 else 1) =
      (∑ j ∈ Finset.range J, reach p Y j) * wrongSomeMass p Y (fun z => z = x) := by
  simpa only [ite_true,mul_zero,add_zero] using prefix_risk hs Y (fun z => z = x) x J

theorem joint_risk_exact {Ω : Type*} [Fintype Ω] {q : Ω → ℝ}
    (hs : ∑ a, p a = 1) (hq : ∑ b, q b = 1)
    (Y : α → Option β) (good : β → Prop) (f : Ω → β) (J : ℕ) :
    jointExpect p q (fun (w : Fin J → α) u => if good (result Y J w (f u)) then 0 else 1) =
      (∑ j ∈ Finset.range J, reach p Y j) * wrongSomeMass p Y good +
      reach p Y J * ∑ u, q u * if good (f u) then 0 else 1 := by
  unfold jointExpect
  simp_rw [prefix_risk hs Y good]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hq,one_mul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem reach_sum (hp : ∀ x, 0 ≤ p x) (hs : ∑ a, p a = 1) (Y : α → Option β)
    (hf : failureMass p Y ≤ 1/3) (J : ℕ) :
    (∀ j, reach p Y j ≤ (1/3:ℝ)^j) ∧
    (∑ j ∈ Finset.range J, reach p Y j) ≤ 3/2 := by
  refine ⟨fun j => (appendix_J7 hp hs Y hf j).1,?_⟩
  have h := (appendix_J7 hp hs Y hf J).2
  rw [attempt_cost_exact hs] at h
  simpa [hs] using h

end
end PaperMath.Graph
