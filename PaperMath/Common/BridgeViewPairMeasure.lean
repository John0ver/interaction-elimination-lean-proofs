module

public import PaperMath.Common.BridgeViewPair

/-! B.49. Project the unpaid success law and retain its density on the second stopped experiment. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

variable {ι β Ω : Type*} [Fintype ι] [Countable β] [MeasurableSpace Ω]

namespace Pair

variable (R : Pair ι β Ω) (x : ι → Bool) (v : β)

/-- Failure witnessed without using a new paid symbol in the second experiment. -/
def wrong : Set (Ω × Stream ι) :=
  {z | R.right z.1 = true ∨ ∃ r, R.S.trace x z.2 = some ⟨some v,r⟩}

theorem wrong_measurable : MeasurableSet (R.wrong x v) := by
  have h : R.wrong x v =
      {z : Ω × Stream ι | R.right z.1 = true} ∪
      ⋃ r : Reads ι, {z | R.S.trace x z.2 = some ⟨some v,r⟩} := by
    ext z
    simp [wrong]
  rw [h]
  exact ((measurableSet_singleton true).preimage (R.mr.comp measurable_fst)).union
    (MeasurableSet.iUnion fun r => (measurableSet_singleton _).preimage (R.mtrace x))

omit [Fintype ι] [Countable β] in
theorem support_wrong (z : Ω × Stream ι) (h : R.record x z ∈ R.support v) :
    z ∈ R.wrong x v := by
  change R.left z.1 = false ∧ (R.right z.1 = true ∨ (R.record x z).2.value = some v) at h
  cases hb : R.right z.1 with
  | true => exact Or.inl hb
  | false =>
    have he := R.S.common R.abort x z (by simp [abort,h.1,hb])
    have hf := h.2.resolve_left (by simp [hb])
    change ((R.S.read R.abort x z).getD ⟨none,[]⟩).value = some v at hf
    rw [he] at hf
    right
    cases hr : R.S.trace x z.2 with
    | none => simp [hr] at hf
    | some a =>
      rw [hr] at hf
      exact ⟨a.reads, by rw [← show a.value = some v from hf]⟩

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ι → ℝ}
  (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

abbrev law := forcedLaw R.rule μ hp hp' (fun _ => none) 0 [] x

def projected := ((base μ hp hp').restrict (R.freeSet x v)).map (R.record x)

instance : IsFiniteMeasure (R.projected x v μ hp hp') := by
  unfold projected
  infer_instance

omit [IsProbabilityMeasure μ] in
theorem dominated : R.projected x v μ hp hp' ≤ R.law x μ hp hp' := by
  apply Measure.map_mono _ (R.mrec x)
  exact Measure.restrict_mono_set _ (fun z hz => (R.project x v z hz).1)

theorem density :
    ∃ f : Log Ω ι β → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r, r ∉ R.support v → f r = 0) ∧
      ∀ g : Log Ω ι β → ℝ, (∫ r, f r * g r ∂R.law x μ hp hp') =
        ∫ r, g r ∂R.projected x v μ hp hp' := by
  apply bounded_density (R.dominated x v μ hp hp') (R.ms v)
  apply (ae_map_iff (R.mrec x).aemeasurable (R.ms v)).mpr
  filter_upwards [ae_restrict_mem (R.mf x v)] with z hz
  exact (R.project x v z hz).2.1

theorem failed (f : Log Ω ι β → ℝ) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (hz : ∀ r, r ∉ R.support v → f r = 0) :
    (∫ r, f r ∂R.law x μ hp hp') ≤ (base μ hp hp').real (R.wrong x v) := by
  have hi : (∫ r, f r ∂R.law x μ hp hp') ≤ (R.law x μ hp hp').real (R.support v) := by
    rw [← integral_indicator_one (R.ms v)]
    apply integral_mono_of_nonneg (Eventually.of_forall fun r => (hb r).1)
      ((integrable_const (1:ℝ)).indicator (R.ms v))
    refine Eventually.of_forall fun r => ?_
    by_cases h : r ∈ R.support v
    · rw [Set.indicator_of_mem h]
      exact (hb r).2
    · rw [Set.indicator_of_notMem h,hz r h]
  apply hi.trans
  change (((base μ hp hp').restrict (R.domain x)).map (R.record x)).real _ ≤ _
  rw [Measure.real,Measure.map_apply (R.mrec x) (R.ms v),
    Measure.restrict_apply ((R.mrec x) (R.ms v))]
  exact measureReal_mono fun z hz => R.support_wrong x v z hz.1

end Pair

end PairLaw
end ViewTest

end
end PaperMath.Bridge
