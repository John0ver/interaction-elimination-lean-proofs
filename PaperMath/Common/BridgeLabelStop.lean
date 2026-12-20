module

public import PaperMath.Common.BridgeDualConclusion

/-! E.2. The common stopping event is the union of two measurable abandonment events. Equal labels make the joint law symmetric. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels



variable {ι β T A E : Type*} (P : Rules ι β T A E) (t v : T)

/-- Both tapes remain random. Keep the prescribed common expert labels
and stop as soon as either expert would abandon the record. -/
def both : Rules ι β T A E :=
  { P with expertBit := fun _ e => P.expertBit t e
           expertAbandons := fun _ e H =>
             P.expertAbandons t e H || P.expertAbandons v e H }

theorem both_measurable [MeasurableSpace A] [MeasurableSpace E] (hm : P.MeasurablePolicy) :
    (both P t v).MeasurablePolicy := by
  refine ⟨hm.action,fun _ H b => hm.bit t H b,?_⟩
  intro d H b
  cases b with
  | false =>
    have hf : {e | (both P t v).expertAbandons d e H = false} =
        {e | P.expertAbandons t e H = false} ∩ {e | P.expertAbandons v e H = false} := by
      ext e; simp [both]
    rw [hf]
    exact (hm.abandon t H false).inter (hm.abandon v H false)
  | true =>
    have hf : {e | (both P t v).expertAbandons d e H = true} =
        {e | P.expertAbandons t e H = true} ∪ {e | P.expertAbandons v e H = true} := by
      ext e; simp [both]
    rw [hf]
    exact (hm.abandon t H true).union (hm.abandon v H true)

theorem commute (he : ∀ e H, P.expertBit t e H = P.expertBit v e H) :
    both P t v = both P v t := by
  have hh : P.expertBit t = P.expertBit v := funext fun e => funext (he e)
  unfold both
  rw [hh]
  have hab : (fun (_ : T) e H => P.expertAbandons t e H || P.expertAbandons v e H) =
      (fun (_ : T) e H => P.expertAbandons v e H || P.expertAbandons t e H) := by
    funext _ e H; exact Bool.or_comm _ _
  rw [hab]

end EqualLabels

end
end PaperMath.Bridge
