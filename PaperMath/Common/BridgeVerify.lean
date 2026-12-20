module

public import PaperMath.Common.BridgeWalk

/-! The first rejection ends the verifier. Unused future trials have total probability one, and the actual observation count is the stopped count in C.1. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol BSC CandidateVerifier FiniteStopping FiniteProductLaw
variable {ι : Type*} [Fintype ι]

namespace Program

variable (q p : ι → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)

def verify (q p : ι → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (z : ι → ZMod 2) (T : ℕ) : ℕ → Program ι Bool
  | 0 => pure true
  | n+1 => (trial q p hn hs z T).chain fun fail =>
      if fail then pure false else verify q p hn hs z T n

def passed (p : ι → ℝ) (T : ℕ) {n : ℕ} (w : Fin n → Trial ι T) :=
  decide (∀ i, trialReject p T (w i) = false)

omit [Fintype ι] in
theorem passed_cons (T : ℕ) {n : ℕ} (u : Trial ι T) (w : Fin n → Trial ι T) :
    passed p T (Fin.cons u w) = if trialReject p T u then false else passed p T w := by
  simp only [passed,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  cases trialReject p T u <;> simp

include hn hs in
theorem verify_eval (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (x z : ι → ZMod 2)
    (T n : ℕ) (f : Bool → ℕ → ℝ) :
    (verify q p hn hs z T n).eval p (observedBits x) f =
      expect (trialLaw q p x z T) (fun w : Fin n → Trial ι T =>
        f (passed p T w) (callCount p T n w)) := by
  induction n generalizing f with
  | zero =>
    rw [verify,pure_eval,expect_zero_length]
    simp [passed,callCount]
  | succ n ih =>
    rw [verify,chain_eval,trial_eval q p hn hs hp,expect_succ]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : trialReject p T u = true
    · simp only [passed_cons,hu,ite_true,pure_eval,callCount,Fin.cons_zero,add_zero,
        zero_add,expect_const (trialLaw_sum q p hs hp x z T),duration]
    · simp only [passed_cons,hu,Bool.false_eq_true,ite_false,callCount,Fin.cons_zero,Fin.tail_cons]
      rw [ih]
      congr 2
      funext v
      rw [add_comm]
      rfl

end Program

end
end PaperMath.Bridge
