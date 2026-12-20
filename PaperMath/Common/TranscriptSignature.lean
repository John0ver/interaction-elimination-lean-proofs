module

public import PaperMath.Common.TranscriptExecution

/-! Actual paid-bit/completion-marker signatures. Trace erasure is proved equal
to the previously verified protocol compiler. Success and signature events are
defined from the actual trace, not inserted as an abstract selection premise. -/

@[expose] public section
namespace PaperMath
namespace Transcript
noncomputable section
open scoped Classical
namespace QueryTree
variable {ι β γ : Type*}

def mapOutput (f : β → γ) : QueryTree ι β → QueryTree ι γ
  | .terminal a => .terminal (a.map f)
  | .query i next => .query i (fun b => mapOutput f (next b))

theorem evaluate_mapOutput (f : β → γ) (world : ι → Bool) (tree : QueryTree ι β)
    (w : ℕ → (ι → Bool)) :
    (tree.mapOutput f).evaluate world w = (tree.evaluate world w).map f := by
  induction tree generalizing w with
  | terminal a => rfl
  | query i next ih => exact ih _ _

def AllOutputs (Q : β → Prop) : QueryTree ι β → Prop
  | .terminal a => ∀ b, a = some b → Q b
  | .query _ next => ∀ b, AllOutputs Q (next b)

theorem AllOutputs.answer {Q : β → Prop} {tree : QueryTree ι β} (h : tree.AllOutputs Q)
    (r : tree.Record) (b : β) (hb : tree.answer r = some b) : Q b := by
  induction tree with
  | terminal a => exact h b hb
  | query i next ih => exact ih r.1 (h r.1) r.2 hb

theorem AllOutputs.mono {Q R : β → Prop} {tree : QueryTree ι β} (h : tree.AllOutputs Q)
    (hQR : ∀ b, Q b → R b) : tree.AllOutputs R := by
  induction tree with
  | terminal a => exact fun b hb => hQR b (h b hb)
  | query i next ih => exact fun b => ih b (h b)

end QueryTree
namespace Protocol

inductive SignatureEvent where
  | paid (bit : Bool)
  | completion
  deriving DecidableEq

/-- The source signature omits chosen values and retains paid bits and ordered
completion markers. Parser-assigned speakers are determined from public history. -/
def signature {β : Type*} (H : History β) : List SignatureEvent := H.map fun event =>
  match event with
  | .paid _ b => .paid b
  | .submitted _ => .completion

theorem signature_paid {β : Type*} (H : History β) (who : Speaker) (b : Bool) :
    signature (H ++ [.paid who b]) = signature H ++ [.paid b] := by simp [signature]

theorem signature_submitted {β : Type*} (H : History β) (b : β) :
    signature (H ++ [.submitted b]) = signature H ++ [.completion] := by simp [signature]

inductive PrefixTrace (ι β : Type*) where
  | pending
  | chosen (value : β) (history : History β) (observations : List (ι × Bool))

def PrefixTrace.erase {ι β : Type*} : PrefixTrace ι β → PrefixAnswer β
  | .pending => .pending
  | .chosen b _ _ => .chosen b

namespace Rules
variable {ι β T A E : Type*}

/-- The actual compiler with the complete public history and the actual queried
indices/responses retained at a chosen submission. -/
def actualTrace (P : Rules ι β T A E) (a : A) (t : T) (e : E) (truth : ℕ → β) (target : ℕ) :
    ℕ → History β → List (ι × Bool) → QueryTree ι (PrefixTrace ι β)
  | 0, _, _ => .terminal (some .pending)
  | n + 1, H, priv =>
      if P.expertAbandons t e H then .terminal none else
      match P.agent a H priv with
      | .query i => if P.allowed H i then
          .query i (fun b => P.actualTrace a t e truth target n H (priv ++ [(i, b)])) else .terminal none
      | .sendBit b => if P.parser H = .agent then
          P.actualTrace a t e truth target n (H ++ [.paid .agent b]) priv else .terminal none
      | .takeExpertBit => if P.parser H = .expert then
          P.actualTrace a t e truth target n (H ++ [.paid .expert (P.expertBit t e H)]) priv else .terminal none
      | .submit b => if completed H = target then .terminal (some (.chosen b H priv)) else
          if b = truth (completed H) then
            P.actualTrace a t e truth target n (H ++ [.submitted b]) priv else .terminal none
      | .abandon => .terminal none
      | .stall => .terminal (some .pending)

/-- Keeping the signature and actual observations changes no execution rule. -/
theorem actualTrace_erase (P : Rules ι β T A E) (a : A) (t : T) (e : E) (truth : ℕ → β)
    (target n : ℕ) (H : History β) (priv : List (ι × Bool)) :
    (P.actualTrace a t e truth target n H priv).mapOutput PrefixTrace.erase =
      P.actual a t e truth target n H priv := by
  induction n generalizing H priv with
  | zero => rfl
  | succ n ih =>
    rw [actualTrace, actual]
    split
    · rfl
    · cases ha : P.agent a H priv with
      | query i =>
        dsimp only
        split
        · simp only [QueryTree.mapOutput]
          congr 1
          funext b
          exact ih _ _
        · rfl
      | abandon => rfl
      | stall => rfl
      | sendBit b | takeExpertBit | submit b =>
        dsimp only
        repeat' first | exact ih _ _ | rfl | split

def finiteTrace (P : Rules ι β T A E) (a : A) (t : T) (e : E) (truth : ℕ → β)
    (target n : ℕ) (w : ℕ → (ι → Bool)) (world : ι → Bool) : Option (PrefixTrace ι β) :=
  (P.actualTrace a t e truth target n [] []).evaluate world w

theorem finiteTrace_erase (P : Rules ι β T A E) (a : A) (t : T) (e : E) (truth : ℕ → β)
    (target n : ℕ) (w : ℕ → (ι → Bool)) (world : ι → Bool) :
    (P.finiteTrace a t e truth target n w world).map PrefixTrace.erase =
      P.finiteOutcome a t e truth target n w world := by
  unfold finiteTrace finiteOutcome
  rw [← QueryTree.evaluate_mapOutput, actualTrace_erase]

/-- The tree invariant is proved before selecting a dependent response record. -/
def TraceCompatible (P : Rules ι β T A E) (t : T) (e : E) (truth : ℕ → β)
    (target : ℕ) (H : History β) : PrefixTrace ι β → Prop
  | .pending => True
  | .chosen _ H' _ => ∃ suffix, H' = H ++ suffix ∧ P.ValidScript truth target H suffix ∧ P.Compatible t e H suffix

theorem actualTrace_allOutputs (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (target n : ℕ) (H : History β) (priv : List (ι × Bool))
    (hH : completed H ≤ target) :
    (P.actualTrace a t e truth target n H priv).AllOutputs (P.TraceCompatible t e truth target H) := by
  induction n generalizing H priv with
  | zero =>
    intro b hb
    cases Option.some.inj hb
    trivial
  | succ n ih =>
    rw [actualTrace]
    split
    · intro b hb; contradiction
    · cases ha : P.agent a H priv with
      | query i =>
        dsimp only
        split
        · exact fun b => ih H (priv ++ [(i, b)]) hH
        · intro b hb; contradiction
      | abandon => intro b hb; contradiction
      | stall =>
        intro b hb
        cases Option.some.inj hb
        trivial
      | sendBit bit =>
        dsimp only
        split
        · rename_i hp
          have hi := ih (H ++ [PublicEvent.paid Speaker.agent bit]) priv (by rw [completed_paid]; exact hH)
          apply hi.mono
          intro tr htr
          cases tr with
          | pending => trivial
          | chosen value H' obs =>
            obtain ⟨suffix, hs, hv, hc⟩ := htr
            refine ⟨.paid .agent bit :: suffix, ?_, ⟨hp, hv⟩, hc⟩
            simpa [List.append_assoc] using hs
        · intro b hb; contradiction
      | takeExpertBit =>
        dsimp only
        split
        · rename_i hp
          have hi := ih (H ++ [PublicEvent.paid Speaker.expert (P.expertBit t e H)]) priv
            (by rw [completed_paid]; exact hH)
          apply hi.mono
          intro tr htr
          cases tr with
          | pending => trivial
          | chosen value H' obs =>
            obtain ⟨suffix, hs, hv, hc⟩ := htr
            refine ⟨.paid .expert (P.expertBit t e H) :: suffix, ?_, ⟨hp, hv⟩, ⟨rfl, hc⟩⟩
            simpa [List.append_assoc] using hs
        · intro b hb; contradiction
      | submit value =>
        dsimp only
        split
        · rename_i ht
          intro b hb
          cases Option.some.inj hb
          exact ⟨[], by simp, ht, trivial⟩
        · rename_i ht
          split
          · rename_i hv
            have hi := ih (H ++ [PublicEvent.submitted value]) priv (by rw [completed_submitted]; omega)
            apply hi.mono
            intro tr htr
            cases tr with
            | pending => trivial
            | chosen value' H' obs =>
              obtain ⟨suffix, hs, hvalid, hc⟩ := htr
              refine ⟨.submitted value :: suffix, ?_, ⟨by omega, hv, hvalid⟩, hc⟩
              simpa [List.append_assoc] using hs
          · intro b hb; contradiction

/-- Actual retained traces derive expert compatibility and valid preceding
submissions from execution, rather than postulating them for successful paths. -/
theorem actualTrace_record_compatible (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (target n : ℕ) (H : History β) (priv : List (ι × Bool))
    (hH : completed H ≤ target)
    (r : (P.actualTrace a t e truth target n H priv).Record)
    (b : β) (H' : History β) (obs : List (ι × Bool))
    (hout : (P.actualTrace a t e truth target n H priv).answer r = some (.chosen b H' obs)) :
    ∃ suffix, H' = H ++ suffix ∧ P.ValidScript truth target H suffix ∧ P.Compatible t e H suffix :=
  (P.actualTrace_allOutputs a t e truth target n H priv hH).answer r (.chosen b H' obs) hout

/-- Actual whole-chain success with signature s, witnessed by a finite execution
that makes the last correct complete submission. Earlier truth checks occur
inside actualTrace and every abandonment branch is absent from this event. -/
def successWithSignature (P : Rules ι β T A E) (t : T) (truth : ℕ → β)
    (lastStage : ℕ) (world : ι → Bool) (s : List SignatureEvent) :
    Set ((A × E) × (ℕ → (ι → Bool))) :=
  {z | ∃ n H obs, P.finiteTrace z.1.1 t z.1.2 truth lastStage n z.2 world =
      some (.chosen (truth lastStage) H obs) ∧ signature (H ++ [.submitted (truth lastStage)]) = s}

theorem successWithSignature_subset_completed (P : Rules ι β T A E) (t : T) (truth : ℕ → β)
    (lastStage : ℕ) (world : ι → Bool) (s : List SignatureEvent) :
    P.successWithSignature t truth lastStage world s ⊆
      P.eventualEvent t truth lastStage world (some (.chosen (truth lastStage))) := by
  rintro z ⟨n, H, obs, hn, _⟩
  refine ⟨n, ?_⟩
  rw [← P.finiteTrace_erase z.1.1 t z.1.2 truth lastStage n z.2 world, hn]
  rfl

end Rules
end Protocol
end
end Transcript
end PaperMath
