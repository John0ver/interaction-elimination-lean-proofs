module

public import PaperMath.Common.BridgeScriptProjected
public import PaperMath.Common.BridgeViewAllMeasurable

/-! B.1–B.2. A joint analytic stopping record for two expert records, retaining both original tapes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace Before

variable {ι β T A E : Type*} (P : Rules ι β T A E)

/-- Stop before a paid event, after the first decision to submit,
or upon an earlier abandonment in either simulation. All observations
up to the stop and both tapes are part of the analytic record. -/
def cut : AgentAction ι β → AgentAction ι (Option β)
  | .query i => .query i
  | .submit b => .submit (some b)
  | .stall => .stall
  | _ => .submit none

def decision (k : Bool × Bool × AgentAction ι β) : AgentAction ι (Option β) :=
  if k.1 || k.2.1 then .submit none else cut k.2.2

variable (t v : T)

def first : Rules ι (Option β) Unit (A × E) Unit where
  parser _ := .agent
  allowed _ := P.allowed []
  agent ae _ o := decision (P.expertAbandons t ae.2 [],P.expertAbandons v ae.2 [],
    P.agent ae.1 [] o)
  expertBit _ _ := reply []
  expertAbandons _ _ _ := false

theorem same : shadow (first P t v) (reply []) = first P t v := rfl

theorem first_measurable [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
    (hm : P.MeasurablePolicy) : (first P t v).MeasurablePolicy := by
  refine ⟨?_,?_,?_⟩
  · intro H o d
    have : Countable (AgentAction ι β) := ViewTest.Opening.EndView.countable_action
    let k (z : A × E) := (P.expertAbandons t z.2 [],P.expertAbandons v z.2 [],
      P.agent z.1 [] o)
    have hk (a) : MeasurableSet {z | k z = a} := by
      rcases a with ⟨b,c,a⟩
      simp only [k,Prod.mk.injEq,Set.ofPred_and]
      exact ((hm.abandon _ _ _).preimage measurable_snd).inter
        (((hm.abandon _ _ _).preimage measurable_snd).inter
          ((hm.action _ _ _).preimage measurable_fst))
    have he : {z | (first P t v).agent z H o = d} =
        ⋃ a : {a // decision (ι := ι) (β := β) a = d}, {z | k z = a.val} := by
      ext z
      simp [first,k]
    rw [he]
    exact MeasurableSet.iUnion fun a => hk a.val
  · intro i H b
    by_cases h : reply ([] : History (Option β)) H = b <;> simp [first,h]
  · intro i H b
    cases b <;> simp [first]

abbrev reach (x : ι → Bool) := chosen (first P t v) (fun _ => none) 0 [] x

theorem reach_iff (x : ι → Bool) (z : Sample A E ι) (b : Option β) (o : Reads ι) :
    reach P t v x z = some ⟨b,o⟩ ↔
      ∃ n, (first P t v).finiteTrace z.1 () () (fun _ => none) 0 n z.2 x =
        some (.chosen b [] o) :=
  chosen_iff _ _ _ _ _ _ _

theorem immediate (x : ι → Bool) (z : Sample A E ι)
    (ha : P.expertAbandons t z.1.2 [] = true ∨ P.expertAbandons v z.1.2 [] = true) :
    reach P t v x z = some ⟨none,[]⟩ := by
  apply (reach_iff _ _ _ _ _ _ _).mpr
  refine ⟨1,?_⟩
  rcases ha with h|h <;>
    simp [first,decision,Rules.finiteTrace,Rules.actualTrace,h,completed,QueryTree.evaluate]

end Before

end
end PaperMath.Bridge
