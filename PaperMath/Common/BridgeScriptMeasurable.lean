module

public import PaperMath.Common.BridgeScriptRecord

/-! B.13. Measurable retained records of arbitrary length, including the entire private agent tape. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
  (P : Rules ι β T A E) (hm : P.MeasurablePolicy)

variable (u : ℕ → β) (j : ℕ) (π : History β) (x : ι → Bool)

def alive := {z | chosen P u j π x z ≠ none}

def point (z : A × Stream ι) : Record A ι β :=
  (z.1,(chosen P u j π x z).getD ⟨u j,[]⟩)

def readout (z : Sample A E ι) := point P u j π x (z.1.1,z.2)

instance {ι β : Type*} : MeasurableSpace (Option (Note ι β)) := ⊤
instance {ι β : Type*} : MeasurableSingletonClass (Option (Note ι β)) :=
  ⟨fun _ => trivial⟩

include hm

theorem trial_fiber (n : ℕ) (r : Option (Note ι β)) :
    MeasurableSet {z | trial P u j π x n z = r} :=
  (shadow P (reply π)).measurable_actualTrace_test (shadow_measurable P hm _)
    Prod.fst (fun _ => ()) measurable_fst measurable_const () u j x
    (fun v => mark π v = r) n [] [] Prod.snd measurable_snd

theorem trial_measurable (n : ℕ) : Measurable (trial P u j π x n) :=
  measurable_to_countable fun _ => trial_fiber P hm u j π x n _

theorem chosen_fiber (r : Option (Note ι β)) :
    MeasurableSet {z | chosen P u j π x z = r} :=
  Report.pick_measurable _ _ (trial_fiber P hm u j π x) r

theorem chosen_measurable : Measurable (chosen P u j π x) :=
  measurable_to_countable fun _ => chosen_fiber P hm u j π x _

theorem alive_measurable : MeasurableSet (alive P u j π x) :=
  (chosen_fiber P hm u j π x none).compl

theorem point_measurable : Measurable (point P u j π x) :=
  measurable_fst.prodMk
    ((measurable_of_countable (fun r : Option (Note ι β) => r.getD ⟨u j,[]⟩)).comp
      (chosen_measurable P hm u j π x))

theorem readout_measurable : Measurable (readout P u j π x) :=
  (point_measurable P hm u j π x).comp (measurable_fst.fst.prodMk measurable_snd)

omit hm [Fintype ι] [Countable β] in
theorem answer_measurable (b : β) : MeasurableSet {r : Record A ι β | r.2.value = b} :=
  (show MeasurableSet {v : Note ι β | v.value = b} from trivial).preimage measurable_snd

end ScriptLaw

end
end PaperMath.Bridge
