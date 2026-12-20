module

public import PaperMath.Common.BridgeMix
public import PaperMath.Common.BridgeMean

/-! Adaptive single-stage observations. A test branches only on noisy responses. All continuation randomness comes from an independent private table. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript
variable {ι α β : Type*}

inductive Test (ι α : Type*) where
  | out (a : α)
  | ask (i : ι) (next : Bool → Test ι α)

namespace Test

def eval (p : ι → ℝ) (x : ι → Bool) : Test ι α → (α → ℕ → ℝ) → ℝ
  | .out a, f => f a 0
  | .ask i k, f => ∑ b, responseMass (p i) (x i) b *
      eval p x (k b) (fun a n => f a (n+1))

def join (g : α → Test ι β) : Test ι α → Test ι β
  | .out a => g a
  | .ask i k => .ask i fun b => join g (k b)

theorem eval_join (p : ι → ℝ) (x : ι → Bool) (t : Test ι α) (g : α → Test ι β)
    (f : β → ℕ → ℝ) :
    (t.join g).eval p x f = t.eval p x fun a n =>
      (g a).eval p x (fun b m => f b (m+n)) := by
  induction t generalizing f with
  | out => rfl
  | ask i k ih =>
    rw [join,eval,eval]
    exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (ih b _)

theorem eval_average (p : ι → ℝ) (x : ι → Bool) (t : Test ι α)
    (U : Mix β) (f : β → α → ℕ → ℝ) :
    U.avg (fun u => t.eval p x (f u)) = t.eval p x fun a n => U.avg fun u => f u a n := by
  induction t generalizing f with
  | out => rfl
  | ask i k ih =>
    simp only [eval]
    rw [Mix.avg_sum (f := fun b u =>
      responseMass (p i) (x i) b * (k b).eval p x (fun a n => f u a (n+1)))]
    apply Finset.sum_congr rfl
    intro b _
    rw [Mix.avg_left,ih b (fun u a n => f u a (n+1))]

theorem eval_const (p : ι → ℝ) (x : ι → Bool) (t : Test ι α) (c : ℝ) :
    t.eval p x (fun _ _ => c) = c := by
  induction t with
  | out => rfl
  | ask i k ih =>
    simp only [eval,ih,← Finset.sum_mul]
    cases x i <;> simp [responseMass]

end Test

structure Program (ι α : Type*) where
  law : Mix (Test ι α)

namespace Program

def eval (P : Program ι α) (p : ι → ℝ) (x : ι → Bool) (f : α → ℕ → ℝ) : ℝ :=
  P.law.avg fun t => t.eval p x f

def pure (a : α) : Program ι α := ⟨Mix.fixed (.out a)⟩
def read (i : ι) : Program ι Bool := ⟨Mix.fixed (.ask i (.out ·))⟩
def sample (U : Mix α) : Program ι α := ⟨U.map Test.out⟩

def chain [Fintype α] (P : Program ι α) (Q : α → Program ι β) : Program ι β :=
  ⟨P.law.bind fun t => (Mix.table fun a => (Q a).law).map fun g => t.join g⟩

theorem pure_eval (p : ι → ℝ) (x : ι → Bool) (a : α) (f : α → ℕ → ℝ) :
    (pure a).eval p x f = f a 0 := by rw [eval,pure,Mix.avg_fixed]; rfl

theorem read_eval (p : ι → ℝ) (x : ι → Bool) (i : ι) (f : Bool → ℕ → ℝ) :
    (read i).eval p x f = ∑ b, responseMass (p i) (x i) b * f b 1 := by
  simp only [eval,read,Mix.avg_fixed,Test.eval]

theorem sample_eval (p : ι → ℝ) (x : ι → Bool) (U : Mix α) (f : α → ℕ → ℝ) :
    (sample U).eval p x f = U.avg (fun a => f a 0) := rfl

theorem chain_eval [Fintype α] (P : Program ι α) (Q : α → Program ι β)
    (p : ι → ℝ) (x : ι → Bool) (f : β → ℕ → ℝ) :
    (P.chain Q).eval p x f = P.eval p x fun a n =>
      (Q a).eval p x (fun b m => f b (m+n)) := by
  simp only [eval,chain,Mix.avg_bind,Mix.avg_map,Test.eval_join]
  congr 1
  funext t
  rw [Test.eval_average p x t (Mix.table fun a => (Q a).law) (fun g a n => (g a).eval p x (fun b m => f b (m+n)))]
  congr 1
  funext a n
  exact Mix.marginal (fun a => (Q a).law) a (fun s => s.eval p x (fun b m => f b (m+n)))

theorem eval_const (P : Program ι α) (p : ι → ℝ) (x : ι → Bool) (c : ℝ) :
    P.eval p x (fun _ _ => c) = c := by simp only [eval,Test.eval_const,Mix.avg_const]

end Program

end
end PaperMath.Bridge
