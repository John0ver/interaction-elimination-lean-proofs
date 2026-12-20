module

public import PaperMath.Common.BridgeAttach

/-! Linearity and monotonicity of the exact program value. Additive costs include observations made on failure. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript
variable {ι α β : Type*}

namespace Mix
theorem avg_add (U : Mix α) (f g : α → ℝ) :
    U.avg (fun a => f a + g a) = U.avg f + U.avg g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_mono (U : Mix α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : U.avg f ≤ U.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (U.nonneg i)
end Mix

namespace Test
variable {p : ι → ℝ}

theorem eval_mono (t : Test ι α) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (x : ι → Bool) {f g : α → ℕ → ℝ} (h : ∀ a n, f a n ≤ g a n) :
    t.eval p x f ≤ t.eval p x g := by
  induction t generalizing f g with
  | out => exact h _ _
  | ask i k ih =>
    rw [eval,eval]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (ih b (fun a n => h a (n+1))) (responseMass_nonneg (hp i) (hu i) _ _)

theorem eval_add (t : Test ι α) (p : ι → ℝ) (x : ι → Bool) (f g : α → ℕ → ℝ) :
    t.eval p x (fun a n => f a n + g a n) = t.eval p x f + t.eval p x g := by
  induction t generalizing f g with
  | out => rfl
  | ask i k ih =>
    simp only [eval]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [← mul_add,← ih b]

theorem eval_left (t : Test ι α) (p : ι → ℝ) (x : ι → Bool) (c : ℝ) (f : α → ℕ → ℝ) :
    t.eval p x (fun a n => c * f a n) = c * t.eval p x f := by
  induction t generalizing f with
  | out => rfl
  | ask i k ih =>
    simp only [eval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_left_comm c,← ih b]

end Test

namespace Program

theorem eval_mono (P : Program ι α) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (x : ι → Bool) {f g : α → ℕ → ℝ} (h : ∀ a n, f a n ≤ g a n) :
    P.eval p x f ≤ P.eval p x g :=
  P.law.avg_mono fun t => t.eval_mono hp hu x h

theorem eval_add (P : Program ι α) (p : ι → ℝ) (x : ι → Bool) (f g : α → ℕ → ℝ) :
    P.eval p x (fun a n => f a n + g a n) = P.eval p x f + P.eval p x g := by
  simp only [eval,Test.eval_add,Mix.avg_add]

end Program

namespace Script

theorem avg_const (p : ι → ℝ) (x : ι → Bool) (truth : ℕ → β) (q : Script ι β)
    (j : ℕ) (c : ℝ) : q.avg p x truth j (fun _ _ => c) = c := by
  induction q generalizing j with
  | last => rfl
  | step b q ih => rw [avg]; split; exact ih _; rfl
  | ask i k ih => rw [avg]; simp only [ih,← Finset.sum_mul,responseMass_sum,one_mul]

theorem avg_linear (p : ι → ℝ) (x : ι → Bool) (truth : ℕ → β) (q : Script ι β)
    (j : ℕ) (c d : ℝ) (f : Bool → ℕ → ℝ) :
    q.avg p x truth j (fun a n => c + d * f a n) = c + d * q.avg p x truth j f := by
  induction q generalizing j f with
  | last => rfl
  | step b q ih => rw [avg,avg]; split; exact ih _ _; rfl
  | ask i k ih =>
    rw [avg,avg]
    have hz (b : Bool) := ih b j (fun a n => f a (n+1))
    simp only [hz,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,responseMass_sum,one_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Script

end
end PaperMath.Bridge
