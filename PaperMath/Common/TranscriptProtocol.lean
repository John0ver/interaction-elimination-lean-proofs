module

public import PaperMath.Common.TranscriptPruning

/-! Event-level protocol semantics for the scripted-prefix bridge in B.2.
Private queries do not advance public history. No private query, count, clock,
or waiting signal is an argument to an expert rule. Complete submissions can
preempt the next scheduled paid expert bit. Private abandonment is absorbing.
The finite fuel is an analytic event truncation, not an execution-time bound. -/

@[expose] public section
namespace PaperMath
namespace Transcript
namespace Protocol
noncomputable section
open scoped Classical

inductive Speaker where
  | agent
  | expert
  deriving DecidableEq

/-- Only successful earlier submissions remain in a nonterminal public prefix;
an incorrect complete submission causes absorbing failure immediately. -/
inductive PublicEvent (β : Type*) where
  | paid (speaker : Speaker) (bit : Bool)
  | submitted (value : β)
  deriving DecidableEq

abbrev History (β : Type*) := List (PublicEvent β)

def completed {β : Type*} (H : History β) : ℕ :=
  H.countP (fun event => match event with | .paid _ _ => false | .submitted _ => true)

theorem completed_paid {β : Type*} (H : History β) (who : Speaker) (b : Bool) :
    completed (H ++ [.paid who b]) = completed H := by simp [completed]

theorem completed_submitted {β : Type*} (H : History β) (b : β) :
    completed (H ++ [.submitted b]) = completed H + 1 := by simp [completed]

/-- `takeExpertBit` consumes the parser's already scheduled paid bit and sends
no separate public request. `stall` represents private nontermination before
the next observation or public event, with no retained success mass. -/
inductive AgentAction (ι β : Type*) where
  | query (i : ι)
  | sendBit (b : Bool)
  | takeExpertBit
  | submit (value : β)
  | abandon
  | stall

inductive PrefixAnswer (β : Type*) where
  | pending
  | chosen (value : β)
  deriving DecidableEq

/-- Original policy tapes are arguments fixed throughout execution. The expert
bit is the canonical extension at every public history, including after private
abandonment. Abandonment remains actual absorbing failure. -/
structure Rules (ι β T A E : Type*) where
  parser : History β → Speaker
  allowed : History β → ι → Bool
  agent : A → History β → List (ι × Bool) → AgentAction ι β
  expertBit : T → E → History β → Bool
  expertAbandons : T → E → History β → Bool

namespace Rules
variable {ι β T A E : Type*}

/-- A finite successful public script before submission at target stage. -/
def ValidScript (P : Rules ι β T A E) (truth : ℕ → β) (target : ℕ) :
    History β → List (PublicEvent β) → Prop
  | H, [] => completed H = target
  | H, PublicEvent.paid who b :: script =>
      P.parser H = who ∧ P.ValidScript truth target (H ++ [.paid who b]) script
  | H, PublicEvent.submitted b :: script =>
      completed H < target ∧ b = truth (completed H) ∧
        P.ValidScript truth target (H ++ [.submitted b]) script

/-- Expert compatibility uses only its record, original tape, and prescribed
public histories, and imposes no survival condition. -/
def Compatible (P : Rules ι β T A E) (t : T) (e : E) :
    History β → List (PublicEvent β) → Prop
  | _, [] => True
  | H, PublicEvent.paid .expert b :: script =>
      P.expertBit t e H = b ∧ P.Compatible t e (H ++ [.paid .expert b]) script
  | H, event :: script => P.Compatible t e (H ++ [event]) script

/-- Forced-agent finite prefix, independent of the expert record and tape.
Only an empty consumed script followed by a complete submission is retained. -/
def forced (P : Rules ι β T A E) (a : A) :
    ℕ → History β → List (PublicEvent β) → List (ι × Bool) → QueryTree ι (PrefixAnswer β)
  | 0, _, _, _ => .terminal (some .pending)
  | n + 1, H, script, priv =>
      match P.agent a H priv with
      | .query i => if P.allowed H i then
          .query i (fun b => P.forced a n H script (priv ++ [(i, b)])) else .terminal none
      | .sendBit b => match script with
          | .paid .agent c :: rest => if b = c then
              P.forced a n (H ++ [.paid .agent c]) rest priv else .terminal none
          | _ => .terminal none
      | .takeExpertBit => match script with
          | .paid .expert b :: rest => P.forced a n (H ++ [.paid .expert b]) rest priv
          | _ => .terminal none
      | .submit b => match script with
          | [] => .terminal (some (.chosen b))
          | .submitted c :: rest => if b = c then
              P.forced a n (H ++ [.submitted c]) rest priv else .terminal none
          | _ => .terminal none
      | .abandon => .terminal none
      | .stall => .terminal (some .pending)

/-- The actual finite prefix experiment. Unfinished truncations are pending,
not failures. Wrong earlier submissions and private abandonment are failures;
the current chosen submission is recorded before publication. -/
def actual (P : Rules ι β T A E) (a : A) (t : T) (e : E) (truth : ℕ → β) (target : ℕ) :
    ℕ → History β → List (ι × Bool) → QueryTree ι (PrefixAnswer β)
  | 0, _, _ => .terminal (some .pending)
  | n + 1, H, priv =>
      if P.expertAbandons t e H then .terminal none else
      match P.agent a H priv with
      | .query i => if P.allowed H i then
          .query i (fun b => P.actual a t e truth target n H (priv ++ [(i, b)])) else .terminal none
      | .sendBit b => if P.parser H = .agent then
          P.actual a t e truth target n (H ++ [.paid .agent b]) priv else .terminal none
      | .takeExpertBit => if P.parser H = .expert then
          P.actual a t e truth target n (H ++ [.paid .expert (P.expertBit t e H)]) priv else .terminal none
      | .submit b => if completed H = target then .terminal (some (.chosen b)) else
          if b = truth (completed H) then
            P.actual a t e truth target n (H ++ [.submitted b]) priv else .terminal none
      | .abandon => .terminal none
      | .stall => .terminal (some .pending)

/-- Pending finite truncations are explicitly excluded from the failure event. -/
def goodPrefix (truth : β) : PrefixAnswer β → Bool
  | .pending => true
  | .chosen b => decide (b = truth)

theorem goodPrefix_pending (truth : β) : goodPrefix truth .pending = true := rfl

theorem goodPrefix_chosen {truth wrong : β} (h : wrong ≠ truth) :
    goodPrefix truth (.chosen wrong) = false := by simp [goodPrefix, h]

/-- Every expert-compatible fixed public script gives a structural relation
between the forced prefix and the actual stopped execution. -/
theorem forced_actual_related (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (target : ℕ) (n : ℕ) (H : History β)
    (script : List (PublicEvent β)) (priv : List (ι × Bool))
    (hv : P.ValidScript truth target H script) (hc : P.Compatible t e H script) :
    QueryTree.PrefixRelated (P.forced a n H script priv) (P.actual a t e truth target n H priv) := by
  induction n generalizing H script priv with
  | zero => exact .submitted (PrefixAnswer.pending (β := β))
  | succ n ih =>
    by_cases hab : P.expertAbandons t e H = true
    · simp only [actual, hab, ite_true]
      exact .abandoned _
    · simp only [actual, hab]
      cases ha : P.agent a H priv with
      | query i =>
        simp only [forced, ha]
        by_cases hallow : P.allowed H i = true
        · simp only [hallow, ite_true]
          exact .queried i _ _ (fun b => ih H script (priv ++ [(i, b)]) hv hc)
        · simp only [hallow]
          exact .rejected _
      | sendBit b =>
        simp only [forced, ha]
        cases script with
        | nil => exact .rejected _
        | cons event rest =>
          cases event with
          | submitted c => exact .rejected _
          | paid who c =>
            cases who with
            | expert => exact .rejected _
            | agent =>
              by_cases hbc : b = c
              · subst b
                simp only [ite_true, hv.1]
                exact ih _ rest priv hv.2 hc
              · simp only [hbc, ite_false]
                exact .rejected _
      | takeExpertBit =>
        simp only [forced, ha]
        cases script with
        | nil => exact .rejected _
        | cons event rest =>
          cases event with
          | submitted b => exact .rejected _
          | paid who b =>
            cases who with
            | agent => exact .rejected _
            | expert =>
              simp only [hv.1, ite_true, hc.1]
              exact ih _ rest priv hv.2 hc.2
      | submit b =>
        simp only [forced, ha]
        cases script with
        | nil =>
          simp only [show completed H = target from hv, ite_true]
          exact .submitted (PrefixAnswer.chosen b)
        | cons event rest =>
          cases event with
          | paid who c => exact .rejected _
          | submitted c =>
            by_cases hbc : b = c
            · subst b
              have hi := ih (H ++ [.submitted c]) rest priv hv.2.2 hc
              simpa [Nat.ne_of_lt hv.1, hv.2.1] using hi
            · simp only [hbc, ite_false]
              exact .rejected _
      | abandon => simp only [forced, ha]; exact .rejected _
      | stall => simp only [forced, ha]; exact .submitted (PrefixAnswer.pending (β := β))

end Rules
end
end Protocol
end Transcript
end PaperMath
