module

public import PaperMath.Common.BridgeViewPairTilt

/-! B.49. Probability laws for both analytic experiments, with no mass from nonterminating prefixes in the integrals. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

variable {ι β Ω : Type*} [Fintype ι] [Countable β] [MeasurableSpace Ω]

namespace Pair

variable (R : Pair ι β Ω) (x y : ι → Bool) (v : β)
  (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ι → ℝ}
  (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

/-- Complete the stopped law by a null-output record if it never stops.
The latent pair is retained also on that record. -/
def fullLaw : Measure (Log Ω ι β) := (base μ hp hp').map (R.record x)

instance : IsProbabilityMeasure (R.fullLaw x μ hp hp') := by
  constructor
  rw [fullLaw,Measure.map_apply (R.mrec x) MeasurableSet.univ,Set.preimage_univ,measure_univ]

omit [Fintype ι] [Countable β] in
theorem finite_on_support (z : Ω × Stream ι) (hs : R.record x z ∈ R.support v) :
    z ∈ R.domain x := by
  change R.S.read R.abort x z ≠ none
  intro h
  have hv : (R.record x z).2.value = none := by
    change ((R.S.read R.abort x z).getD ⟨none,[]⟩).value = none
    rw [h]
    rfl
  rcases hs.2 with ha|ha
  · have he := R.S.early R.abort x z (by
      change R.right z.1 = true at ha
      simp [abort,ha])
    simp [h] at he
  · simp [hv] at ha

omit [IsProbabilityMeasure μ] in
/-- No contribution from the completion record for supported tests.
The comparison on the finite prefixes therefore applies without change. -/
theorem supported_test (g : Log Ω ι β → ℝ) (hm : Measurable g)
    (hz : ∀ r, r ∉ R.support v → g r = 0) :
    (∫ r, g r ∂R.fullLaw x μ hp hp') = ∫ r, g r ∂R.law x μ hp hp' := by
  unfold fullLaw
  change (∫ r, g r ∂(base μ hp hp').map (R.record x)) =
    ∫ r, g r ∂((base μ hp hp').restrict (R.domain x)).map (R.record x)
  rw [integral_map (R.mrec x).aemeasurable hm.aestronglyMeasurable,
    integral_map (R.mrec x).aemeasurable hm.aestronglyMeasurable,
    ← integral_indicator (alive_measurable _ R.policy (fun _ => none) 0 [] x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases h : z ∈ R.domain x
  · exact (Set.indicator_of_mem h (fun w => g (R.record x w))).symm
  · rw [Set.indicator_of_notMem h]
    exact hz _ (fun hs => h (R.finite_on_support x v z hs))

theorem probability_chain (hl : ∀ i, 1/8 ≤ p i) (hh : ∀ i, p i ≤ 3/8) :
    ∃ f : Log Ω ι β → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r, r ∉ R.support v → f r = 0) ∧
      (∀ g : Log Ω ι β → ℝ, Measurable g →
        (∫ r, f r * g r ∂R.fullLaw x μ hp hp') = ∫ r, g r ∂R.projected x v μ hp hp') ∧
      (∫ r, f r ∂R.fullLaw y μ hp hp') ≤ (base μ hp hp').real (R.wrong y v) ∧
      (∫ r, tilt (diff x y) f r ∂R.fullLaw x μ hp hp') ≤
        (∫ r, f r ∂R.fullLaw y μ hp hp') ∧
      (∫ r, tilt (diff x y) f r ∂R.fullLaw x μ hp hp') =
        (∫ z in R.freeSet x v, (1/7:ℝ) ^ R.changed x y z ∂base μ hp hp') ∧
      (∫ z in R.freeSet x v, (1/7:ℝ) ^ R.calls x z ∂base μ hp hp') ≤
        ∫ z in R.freeSet x v, (1/7:ℝ) ^ R.changed x y z ∂base μ hp hp' := by
  obtain ⟨f,hf,hb,hz,he,hr,hc,hd,hn⟩ := R.integral_chain x y v μ hp hp' hl hh
  have ht : Measurable (tilt (diff x y) f) :=
    (discount_measurable _).mul hf
  have hz' (r) (hs : r ∉ R.support v) : tilt (diff x y) f r = 0 := by
    simp [tilt,hz r hs]
  have ha := R.supported_test x v μ hp hp' _ ht hz'
  have hy := R.supported_test y v μ hp hp' f hf hz
  refine ⟨f,hf,hb,hz,?_,hy.trans_le hr,ha.trans_le (hc.trans_eq hy.symm),ha.trans hd,hn⟩
  intro g hg
  exact (R.supported_test x v μ hp hp' _ (hf.mul hg) fun r h => by
    simp [hz r h]).trans (he g)

end Pair

end PairLaw
end ViewTest

end
end PaperMath.Bridge
