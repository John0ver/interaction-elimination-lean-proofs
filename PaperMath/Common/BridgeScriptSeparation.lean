module

public import PaperMath.Common.BridgeScriptVirtual

/-! B.13. Independence of an expert compatibility event and an arbitrary retained event on the agent tape and observations. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw



variable {A E N : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace N]
  (μA : Measure A) (μE : Measure E) (μN : Measure N)
  [IsProbabilityMeasure μA] [IsProbabilityMeasure μE] [IsProbabilityMeasure μN]

theorem separate :
    MeasurePreserving (fun z : (A × E) × N => (z.1.2,z.1.1,z.2))
      ((μA.prod μE).prod μN) (μE.prod (μA.prod μN)) := by
  have hs : MeasurePreserving Prod.swap (μA.prod μE) (μE.prod μA) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  exact (measurePreserving_prodAssoc μE μA μN).comp
    (hs.prod (MeasurePreserving.id μN))

theorem rectangle {C : Set E} {D : Set (A × N)} (hc : MeasurableSet C) (hd : MeasurableSet D) :
    ((μA.prod μE).prod μN) {z | z.1.2 ∈ C ∧ (z.1.1,z.2) ∈ D} =
      μE C * (μA.prod μN) D := by
  have h := separate μA μE μN
  rw [← Measure.prod_prod,← h.map_eq,Measure.map_apply h.measurable (hc.prod hd)]
  rfl

end ScriptLaw

end
end PaperMath.Bridge
