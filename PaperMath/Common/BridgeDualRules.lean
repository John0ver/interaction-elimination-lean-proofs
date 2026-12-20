module

public import PaperMath.Common.BridgeScriptProjected
public import PaperMath.Common.BridgeViewAllMeasurable
public import PaperMath.Appendix.B5

/-! B.35–B.37. Simulate two deterministic expert records and stop before any disputed expert bit, or at either private abandonment. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace Dual

variable {ι β T A E : Type*} (P : Rules ι β T A E)

variable (t v : T) (e : E)

/-- This is a stopping operation on the analytical history. It has no
observable output and adds no action to the original protocol. -/
def check (H : History β) : AgentAction ι β → AgentAction ι β
  | .takeExpertBit =>
      if P.expertBit t e H = P.expertBit v e H then .takeExpertBit else .abandon
  | d => d

def pair : Rules ι β T A E where
  parser := P.parser
  allowed := P.allowed
  agent a H o := check P t v e H (P.agent a H o)
  expertBit _ _ := P.expertBit t e
  expertAbandons _ _ H := P.expertAbandons t e H || P.expertAbandons v e H

theorem pair_measurable [Countable ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
    (hm : P.MeasurablePolicy) : (pair P t v e).MeasurablePolicy := by
  refine ⟨?_,?_,?_⟩
  · have : Countable (AgentAction ι β) := ViewTest.Opening.EndView.countable_action
    intro H o d
    have he : {a | (pair P t v e).agent a H o = d} =
        ⋃ c : {c // check P t v e H c = d}, {a | P.agent a H o = c.val} := by
      ext a
      simp [pair]
    rw [he]
    exact MeasurableSet.iUnion fun c => hm.action H o c.val
  · intro i H b
    by_cases h : P.expertBit t e H = b <;> simp [pair,h]
  · intro i H b
    by_cases h : (P.expertAbandons t e H || P.expertAbandons v e H) = b
    · simp only [pair,h]
      simp
    · simp only [pair,h]
      simp

def safe (π : History β) : Prop :=
  P.Compatible t e [] π ∧ P.activeOn t e [] π ∧
  P.Compatible v e [] π ∧ P.activeOn v e [] π

theorem still (H B L : History β)
    (h : P.activeOn t e H (B ++ L)) : P.activeOn t e (H ++ B) L := by
  induction B generalizing H with
  | nil => simpa using h
  | cons d B ih =>
    rw [← List.singleton_append,← List.append_assoc]
    exact ih _ h.2

theorem active_prefix (π : History β) (hs : safe P t v e π) (H : History β) (hh : H <+: π) :
    P.expertAbandons t e H = false ∧ P.expertAbandons v e H = false := by
  obtain ⟨L,rfl⟩ := hh
  have ht := still P t e [] H L hs.2.1
  have hv := still P v e [] H L hs.2.2.2
  rw [List.nil_append] at ht hv
  cases L with
  | nil => exact ⟨Bool.eq_false_iff.mpr ht,Bool.eq_false_iff.mpr hv⟩
  | cons b L => exact ⟨Bool.eq_false_iff.mpr ht.1,Bool.eq_false_iff.mpr hv.1⟩

end Dual

end
end PaperMath.Bridge
