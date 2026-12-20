module

public import PaperMath.Common.BridgeDualMatch

/-! B.37. Transfer any measurable test supported on the given stopped submission to the law of that same forced prefix. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

variable (e : E) (j : Fin m) (π : Log ι) (q : ι → ZMod 2)

abbrev restrictedLaw := forcedLaw X.P X.privateA X.nonnegative X.le_one (X.answer x)
    j.val π (observedBits q)

def liftTest (f : Card A ι → ℝ) (r : Intent A ι) :=
  if r.2.value = X.answer x j.val then f (embed π r) else 0

theorem lift_measurable {f : Card A ι → ℝ} (hf : Measurable f) :
    Measurable (liftTest X x j π f) :=
  Measurable.ite (answer_measurable (X.answer x j.val))
    (hf.comp (embed_measurable π)) measurable_const

theorem lift_bounds {f : Card A ι → ℝ} (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (r) :
    0 ≤ liftTest X x j π f r ∧ liftTest X x j π f r ≤ 1 := by
  unfold liftTest
  split
  · exact hb _
  · simp

variable [Subsingleton E]
  (hj : completed π = j.val) (hs : safe X.P (X.M.mulVec x) (X.M.mulVec y) e π)
  (hp : ∀ k, k < j.val → X.answer x k = X.answer q k)

include hs in
theorem via_samples :
    restrictedLaw X x j π q =
      (X.μ.restrict {z | present X x j π q z}).map (proposal X x j π q) := by
  have hh := appendix_B13 X.P X.measurable X.privateA X.privateE X.nonnegative X.le_one
    (X.answer x) j.val π (observedBits q) (X.M.mulVec x)
  rw [(compatible_all X x y e π hs).1,measure_univ,one_smul] at hh
  rw [restrictedLaw,← hh,ScriptLaw.joint]
  simp only [paired,(compatible_all X x y e π hs).1,Set.mem_univ,true_and]

include hj hs hp in
theorem transfer {f : Card A ι → ℝ} (hf : Measurable f)
    (hz : ∀ r, r ∉ supportSet X x j π → f r = 0) :
    (∫ r, f r ∂stopLaw X x y e j q) =
      ∫ r, liftTest X x j π f r ∂restrictedLaw X x j π q := by
  have hme : MeasurableSet {z | present X x j π q z} :=
    (alive_measurable X.P X.measurable (X.answer x) j.val π (observedBits q)).preimage
      (measurable_fst.fst.prodMk measurable_snd)
  have hmp : Measurable (proposal X x j π q) :=
    readout_measurable X.P X.measurable _ _ _ _
  rw [stopLaw,integral_map (record_measurable X x y e j q).aemeasurable
    hf.aestronglyMeasurable,via_samples X x y e j π q hs,
    integral_map hmp.aemeasurable (lift_measurable X x j π hf).aestronglyMeasurable,
    ← integral_indicator hme]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  by_cases h : record X x y e j q z ∈ supportSet X x j π
  · obtain ⟨ha,hv⟩ := (characterize X x y e j π q hj hs hp z).mp h
    rw [Set.indicator_of_mem (show z ∈ {w | present X x j π q w} from ha)]
    rw [record_eq X x y e j π q hj hs hp z ha hv]
    simp only [liftTest,hv,↓reduceIte]
  · rw [hz _ h]
    by_cases ha : present X x j π q z
    · have hn : (proposal X x j π q z).2.value ≠ X.answer x j.val :=
        fun hv => h ((characterize X x y e j π q hj hs hp z).mpr ⟨ha,hv⟩)
      rw [Set.indicator_of_mem (show z ∈ {w | present X x j π q w} from ha)]
      simp only [liftTest,ite_eq_right hn]
    · rw [Set.indicator_of_notMem (show z ∉ {w | present X x j π q w} from ha)]

end Dual

end
end PaperMath.Bridge
