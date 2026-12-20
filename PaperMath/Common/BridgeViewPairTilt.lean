module

public import PaperMath.Common.BridgeViewPairMeasure

/-! B.49. One likelihood and the exact comparison on the two stopped laws. -/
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

def diff (x y : ι → Bool) (i : ι) : Bool := decide (x i ≠ y i)

def changed (z : Ω × Stream ι) := tally (diff x y) (R.record x z).2.reads

omit [Fintype ι] [Countable β] in
theorem cost_le (z : Ω × Stream ι) (hz : z ∈ R.freeSet x v) :
    R.changed x y z ≤ R.calls x z :=
  (List.countP_le_length (p := fun ib : ι × Bool => diff x y ib.1)).trans
    (R.project x v z hz).2.2

theorem weight :
    (∫ z in R.freeSet x v, (1/7:ℝ) ^ R.calls x z ∂base μ hp hp') ≤
    ∫ z in R.freeSet x v, (1/7:ℝ) ^ R.changed x y z ∂base μ hp hp' := by
  have h : Measurable (fun z => (1/7:ℝ) ^ R.changed x y z) :=
    (discount_measurable (diff x y)).comp (R.mrec x)
  have hi : Integrable (fun z => (1/7:ℝ) ^ R.changed x y z) (base μ hp hp') := by
    apply (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  apply integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hi.integrableOn
  filter_upwards [ae_restrict_mem (R.mf x v)] with z hz
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (R.cost_le x y v z hz)

/-- The latent draws, the stopped observations, and one density on both laws.
No bound on the number of observations occurs in the conclusion. -/
theorem integral_chain (hl : ∀ i, 1/8 ≤ p i) (hh : ∀ i, p i ≤ 3/8) :
    ∃ f : Log Ω ι β → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r, r ∉ R.support v → f r = 0) ∧
      (∀ g : Log Ω ι β → ℝ, (∫ r, f r * g r ∂R.law x μ hp hp') =
        ∫ r, g r ∂R.projected x v μ hp hp') ∧
      (∫ r, f r ∂R.law y μ hp hp') ≤ (base μ hp hp').real (R.wrong y v) ∧
      (∫ r, tilt (diff x y) f r ∂R.law x μ hp hp') ≤ (∫ r, f r ∂R.law y μ hp hp') ∧
      (∫ r, tilt (diff x y) f r ∂R.law x μ hp hp') =
        (∫ z in R.freeSet x v, (1/7:ℝ) ^ R.changed x y z ∂base μ hp hp') ∧
      (∫ z in R.freeSet x v, (1/7:ℝ) ^ R.calls x z ∂base μ hp hp') ≤
        ∫ z in R.freeSet x v, (1/7:ℝ) ^ R.changed x y z ∂base μ hp hp' := by
  obtain ⟨f,hf,hb,hz,he⟩ := R.density x v μ hp hp'
  have hcov : R.rule.Covers 0 x y (diff x y) := by
    intro H i _ _ h
    simp [diff,h]
  refine ⟨f,hf,hb,hz,he,R.failed y v μ hp hp' f hb hz,?_,?_,R.weight x y v μ hp hp'⟩
  · exact likelihood R.rule R.policy μ hp hp' (fun _ => none) 0 [] x y (diff x y) hcov
      hl hh hf hb
  · have h := he (discount (diff x y))
    rw [projected,integral_map (R.mrec x).aemeasurable
      (discount_measurable (diff x y)).aestronglyMeasurable] at h
    exact (integral_congr_ae (Eventually.of_forall fun r =>
      mul_comm (discount (diff x y) r) (f r))).trans h

end Pair

end PairLaw
end ViewTest

end
end PaperMath.Bridge
