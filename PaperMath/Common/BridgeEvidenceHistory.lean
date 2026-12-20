module

public import PaperMath.Common.BridgeClasses

/-! Invertible relabeling of complete submissions. Paid messages, parser decisions and local query permissions are preserved. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory Fees
variable {ι β T A E : Type*}

namespace Coordinates

variable (e : β ≃ β)

def event : PublicEvent β → PublicEvent β
  | .paid a b => .paid a b
  | .submitted b => .submitted (e b)

def hist (H : History β) := H.map (event e)

theorem past (H : History β) : hist e.symm (hist e H) = H := by
  induction H with
  | nil => rfl
  | cons a H ih => cases a <;> simp [hist,event] at ih ⊢ <;> exact ih

theorem future (H : History β) : hist e (hist e.symm H) = H := past e.symm H

theorem history_paid (H : History β) (a : Speaker) (b : Bool) :
    hist e (H ++ [.paid a b]) = hist e H ++ [.paid a b] := by simp [hist,event]

theorem history_submitted (H : History β) (b : β) :
    hist e (H ++ [.submitted b]) = hist e H ++ [.submitted (e b)] := by simp [hist,event]

theorem count (H : History β) : completed (hist e H) = completed H := by
  induction H with
  | nil => rfl
  | cons a H ih =>
    cases a <;> simp [hist,event,completed] at ih ⊢ <;> exact ih

theorem paid (H : History β) : paidWord (hist e H) = paidWord H := by
  induction H with
  | nil => rfl
  | cons a H ih =>
    cases a <;> simp [hist,event,paidWord] at ih ⊢ <;> exact ih

theorem charge (H : History β) : paidLength (hist e H) = paidLength H := by
  rw [← paidWord_length,paid,paidWord_length]

def move : AgentAction ι β → AgentAction ι β
  | .query i => .query i
  | .sendBit b => .sendBit b
  | .takeExpertBit => .takeExpertBit
  | .submit b => .submit (e b)
  | .abandon => .abandon
  | .stall => .stall

theorem undo (a : AgentAction ι β) : move e.symm (move e a) = a := by
  cases a <;> simp [move]

theorem moved (a d : AgentAction ι β) : move e a = d ↔ a = move e.symm d := by
  constructor
  · rintro rfl; exact (undo e _).symm
  · rintro rfl; exact undo e.symm _

theorem phase (a : AgentAction ι β) (q : Prop) :
    AtLeaf q (move e a) ↔ AtLeaf q a := by cases a <;> rfl

def rules (P : Rules ι β T A E) : Rules ι β T A E where
  parser H := P.parser (hist e.symm H)
  allowed H := P.allowed (hist e.symm H)
  agent a H o := move e (P.agent a (hist e.symm H) o)
  expertBit t v H := P.expertBit t v (hist e.symm H)
  expertAbandons t v H := P.expertAbandons t v (hist e.symm H)

theorem measurable [MeasurableSpace A] [MeasurableSpace E] {P : Rules ι β T A E}
    (h : P.MeasurablePolicy) : (rules e P).MeasurablePolicy where
  action H o a := by simp only [rules,moved]; exact h.action _ _ _
  bit t H b := h.bit _ _ _
  abandon t H b := h.abandon _ _ _

theorem local_queries {P : Rules ι β T A E} {s : ι → ℕ} (h : P.LocalQueries s) :
    (rules e P).LocalQueries s := by
  intro H i hi
  exact (h (hist e.symm H) i hi).trans (count e.symm _)

end Coordinates

end
end PaperMath.Bridge
