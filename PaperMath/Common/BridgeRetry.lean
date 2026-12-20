module

public import PaperMath.Common.BridgeArray
public import PaperMath.Common.RetryFallback

/-! A finite retry policy, stopping after the first accepted attempt. An independent fallback is queried only on exhaustion. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open FiniteProductLaw RetryFallback
variable {ι α σ τ : Type*}

namespace Program

variable [Fintype α] [Fintype σ] [Fintype τ]

def retries (P : Program ι (Option α)) : ℕ → Program ι (Option α)
  | 0 => pure none
  | n+1 => P.chain fun a => match a with
    | some b => pure (some b)
    | none => retries P n

def Gives (P : Program ι α) (p : ι → ℝ) (x : ι → Bool)
    (w : σ → ℝ) (g : σ → α) (c : σ → ℕ) : Prop :=
  ∀ f : α → ℕ → ℝ, P.eval p x f = ∑ s, w s * f (g s) (c s)

theorem retries_gives (P : Program ι (Option α)) (p : ι → ℝ) (x : ι → Bool)
    (w : σ → ℝ) (g : σ → Option α) (c : σ → ℕ) (hs : ∑ s, w s = 1)
    (h : P.Gives p x w g c) (n : ℕ) :
    (P.retries n).Gives p x (weight w) (retry g n) (attemptCalls g c n) := by
  intro f
  change _ = expect w (fun s => f (retry g n s) (attemptCalls g c n s))
  induction n generalizing f with
  | zero => rw [retries,pure_eval,expect_zero_length]; rfl
  | succ n ih =>
    rw [retries,chain_eval,h,expect_succ]
    apply Finset.sum_congr rfl
    intro s _
    cases hcase : g s with
    | some a =>
      simp only [pure_eval,zero_add,retry,attemptCalls,Fin.cons_zero,hcase,add_zero,
        expect_const hs]
    | none =>
      simp only [retry,attemptCalls,Fin.cons_zero,Fin.cons_succ,hcase]
      rw [ih]
      congr 2
      funext v
      rw [add_comm]

def fallback (P : Program ι (Option α)) (Q : Program ι α) (n : ℕ) : Program ι α :=
  (P.retries n).chain fun a => match a with
    | some b => pure b
    | none => Q

theorem fallback_gives (P : Program ι (Option α)) (Q : Program ι α) (p : ι → ℝ) (x : ι → Bool)
    (w : σ → ℝ) (g : σ → Option α) (c : σ → ℕ) (hs : ∑ s, w s = 1)
    (h : P.Gives p x w g c) (v : τ → ℝ) (d : τ → α) (k : τ → ℕ) (hv : ∑ s, v s = 1)
    (hq : Q.Gives p x v d k) (n : ℕ) :
    (P.fallback Q n).Gives p x (jointWeight w v)
      (fun u => result g n u.1 (d u.2)) (fun u => totalCalls g c n u.1 (k u.2)) := by
  intro f
  rw [fallback,chain_eval,retries_gives P p x w g c hs h n,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  simp only [jointWeight,mul_assoc,← Finset.mul_sum]
  cases hr : retry g n s with
  | some b => simp [pure_eval,result,totalCalls,hr,← Finset.sum_mul,hv]
  | none =>
    simp only [result,totalCalls,hr,ite_true,Option.getD_none]
    congr 1
    rw [hq]
    apply Finset.sum_congr rfl
    intro u _
    rw [add_comm]

end Program

end
end PaperMath.Bridge
