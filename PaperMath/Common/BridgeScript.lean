module

public import PaperMath.Theorem31

/-! A finite observation policy following an initial fixed-length message. The agent reads only the public transcript, its own questions and the answers. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation
variable {ι β T A : Type*}

inductive Script (ι β : Type*) where
  | last (value : β)
  | step (value : β) (next : Script ι β)
  | ask (i : ι) (next : Bool → Script ι β)

abbrev Reads (ι : Type*) := List (ι × Bool)
abbrev Noise (ι : Type*) := ℕ → ι → Bool

namespace Script

def Valid (stage : ι → ℕ) (lastStage : ℕ) : Script ι β → ℕ → Prop
  | .last _, j => j = lastStage
  | .step _ q, j => j < lastStage ∧ Valid stage lastStage q (j+1)
  | .ask i k, j => stage i = j ∧ ∀ b, Valid stage lastStage (k b) j

/-- Replay only the private answers and the number of accepted submissions. -/
def scan : Script ι β → ℕ → Reads ι → AgentAction ι β
  | .last b, _, _ => .submit b
  | .step b _, 0, _ => .submit b
  | .step _ q, n+1, r => scan q n r
  | .ask i _, _, [] => .query i
  | .ask _ k, n, (_,b)::r => scan (k b) n r

/-- Retain every question made before absorption, including on a wrong path. -/
def track (truth : ℕ → β) : Script ι β → ℕ → Reads ι → QueryTree ι (Reads ι × Bool)
  | .last b, j, r => .terminal (some (r,decide (b = truth j)))
  | .step b q, j, r => if b = truth j then track truth q (j+1) r
      else .terminal (some (r,false))
  | .ask i k, j, r => .query i (fun b => track truth (k b) j (r ++ [(i,b)]))

def run (truth : ℕ → β) (world : ι → Bool) (q : Script ι β) (j : ℕ)
    (r : Reads ι) (w : Noise ι) : Reads ι × Bool :=
  ((q.track truth j r).evaluate world w).getD ([],false)

theorem earlier (truth : ℕ → β) (world : ι → Bool) (q : Script ι β) (j : ℕ)
    (r : Reads ι) (w : Noise ι) : r <+: (q.run truth world j r w).1 := by
  induction q generalizing j r w with
  | last => exact List.prefix_refl _
  | step b q ih =>
    unfold run
    rw [track]
    split
    · exact ih _ _ _
    · exact List.prefix_refl _
  | ask i k ih =>
    exact (List.prefix_append r [(i,Bool.xor (world i) (w 0 i))]).trans
      (ih (Bool.xor (world i) (w 0 i)) j _ (fun n => w (n+1)))

end Script

def paidWord (H : History β) : List Bool :=
  H.filterMap fun ev => match ev with
    | .paid _ b => some b
    | .submitted _ => none

theorem paidWord_length (H : History β) : (paidWord H).length = paidLength H := by
  induction H with
  | nil => rfl
  | cons e H ih =>
    cases e <;> simp [paidWord,paidLength] at ih ⊢ <;> omega

theorem paidWord_bit (H : History β) (b : Bool) :
    paidWord (H ++ [.paid .expert b]) = paidWord H ++ [b] := by simp [paidWord]

theorem paidWord_step (H : History β) (b : β) :
    paidWord (H ++ [.submitted b]) = paidWord H := by simp [paidWord]

structure Lesson (ι β T A : Type*) where
  stage : ι → ℕ
  target : ℕ
  width : ℕ
  send : T → List Bool
  size : ∀ t, (send t).length = width
  plan : A → List Bool → Script ι β
  valid : ∀ a t, (plan a (send t)).Valid stage target 0

namespace Lesson
variable (D : Lesson ι β T A)

def rules : Rules ι β T A Unit where
  parser _ := .expert
  allowed H i := decide (D.stage i = completed H)
  agent a H r := if (paidWord H).length < D.width then .takeExpertBit
    else (D.plan a (paidWord H)).scan (completed H) r
  expertBit t _ H := (D.send t)[(paidWord H).length]?.getD false
  expertAbandons _ _ _ := false

theorem local_queries : D.rules.LocalQueries D.stage :=
  fun _ _ h => of_decide_eq_true h

theorem measurable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    D.rules.MeasurablePolicy :=
  ⟨fun _ _ _ => Set.to_countable _ |>.measurableSet,
    fun _ _ _ => Set.to_countable _ |>.measurableSet,
    fun _ _ _ => Set.to_countable _ |>.measurableSet⟩

end Lesson

end
end PaperMath.Bridge
