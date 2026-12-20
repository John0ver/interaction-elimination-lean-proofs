module

public import PaperMath.Common.BridgeProgram

/-! Put a single-block experiment in the current block of a larger workflow. Its continuation depends on the submitted word, with fresh private randomness. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript
variable {ι κ α β : Type*}

namespace Test

def attach (loc : ι → κ) (g : α → Script κ β) : Test ι α → Script κ β
  | .out a => g a
  | .ask i k => .ask (loc i) fun b => attach loc g (k b)

theorem attach_valid (loc : ι → κ) (g : α → Script κ β) (t : Test ι α)
    (stage : κ → ℕ) (lastStage j : ℕ) (hl : ∀ i, stage (loc i) = j)
    (hg : ∀ a, (g a).Valid stage lastStage j) :
    (t.attach loc g).Valid stage lastStage j := by
  induction t with
  | out a => exact hg a
  | ask i k ih => exact ⟨hl i,ih⟩

theorem attach_avg (loc : ι → κ) (g : α → Script κ β) (t : Test ι α)
    (p : κ → ℝ) (x : κ → Bool) (truth : ℕ → β) (j : ℕ) (f : Bool → ℕ → ℝ) :
    (t.attach loc g).avg p x truth j f =
      t.eval (p ∘ loc) (x ∘ loc) fun a n =>
        (g a).avg p x truth j (fun b d => f b (d+n)) := by
  induction t generalizing f with
  | out => rfl
  | ask i k ih =>
    rw [attach,Script.avg,eval]
    exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (ih b _)

end Test

namespace Program
variable [Fintype α]

def liftStage (P : Program ι α) (loc : ι → κ) (G : α → Mix (Script κ β)) :
    Mix (Script κ β) :=
  P.law.bind fun t => (Mix.table G).map (fun g => t.attach loc g)

theorem stage_valid (P : Program ι α) (loc : ι → κ) (G : α → Mix (Script κ β))
    (stage : κ → ℕ) (lastStage j : ℕ) (hl : ∀ i, stage (loc i) = j)
    (hg : ∀ a, (G a).Every fun q => q.Valid stage lastStage j) :
    (P.liftStage loc G).Every (fun q => q.Valid stage lastStage j) := by
  apply Mix.every_bind
  intro i k
  exact Test.attach_valid _ _ _ _ _ _ hl
    (Mix.table_every G (f := fun _ q => q.Valid stage lastStage j) hg k)

theorem stage_avg (P : Program ι α) (loc : ι → κ) (G : α → Mix (Script κ β))
    (p : κ → ℝ) (x : κ → Bool) (truth : ℕ → β) (j : ℕ) (f : Bool → ℕ → ℝ) :
    (P.liftStage loc G).avg (fun s => s.avg p x truth j f) =
      P.eval (p ∘ loc) (x ∘ loc) fun a n =>
        (G a).avg fun s => s.avg p x truth j (fun b d => f b (d+n)) := by
  simp only [liftStage,Mix.avg_bind,Mix.avg_map,Test.attach_avg,eval]
  congr 1
  funext t
  rw [Test.eval_average _ _ t (Mix.table G)
    (fun g a n => (g a).avg p x truth j (fun b d => f b (d+n)))]
  congr 1
  funext a n
  exact Mix.marginal G a (fun s => s.avg p x truth j (fun b d => f b (d+n)))

end Program

end
end PaperMath.Bridge
