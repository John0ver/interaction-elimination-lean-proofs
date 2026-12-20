module

public import PaperMath.Common.BridgeScriptTilt
public import PaperMath.Common.BridgeScriptLaw

/-! B.16. Bounded tests of the retained record converge in expectation without a common stopping bound. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
  (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
  (μA : Measure A) [IsProbabilityMeasure μA]
  {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

variable {f : Record A ι β → ℝ}

omit [Fintype ι] [Countable β] [MeasurableSpace A] in
theorem payout_bound (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (a : A) (v : Option (Note ι β)) :
    ‖payoff f a v‖ ≤ 1 := by
  cases v with
  | none => simp [payoff]
  | some r =>
    rw [payoff,Real.norm_eq_abs,abs_of_nonneg (hf _).1]
    exact (hf _).2

theorem payout_measurable (hf : Measurable f) (k : A × Stream ι → Option (Note ι β))
    (hk : Measurable k) : Measurable (fun z => payoff f z.1 (k z)) := by
  intro S hS
  have he : (fun z => payoff f z.1 (k z)) ⁻¹' S =
      ⋃ v, {z | k z = v} ∩ {z : A × Stream ι | payoff f z.1 v ∈ S} := by
    ext z
    simp
  rw [he]
  apply MeasurableSet.iUnion
  intro v
  refine (hk (measurableSet_singleton v)).inter ?_
  cases v with
  | none => exact measurable_const hS
  | some r => exact (hf.comp (measurable_fst.prodMk measurable_const)) hS

variable (u : ℕ → β) (j : ℕ) (π : History β) (x : ι → Bool)

include hm

theorem finite_payoff (hf : Measurable f) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (n : ℕ) :
    Integrable (fun z => payoff f z.1 (trial P u j π x n z)) (base μA hp hp') :=
  (integrable_const (1:ℝ)).mono'
    (payout_measurable hf _ (trial_measurable P hm u j π x n)).aestronglyMeasurable
    (Eventually.of_forall fun _ => payout_bound hb _ _)

theorem payoff_limit (hf : Measurable f) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    Tendsto (fun n => ∫ z, payoff f z.1 (trial P u j π x n z) ∂base μA hp hp') atTop
      (nhds (∫ r, f r ∂forcedLaw P μA hp hp' u j π x)) := by
  have hh : (∫ r, f r ∂forcedLaw P μA hp hp' u j π x) =
      ∫ z, payoff f z.1 (chosen P u j π x z) ∂base μA hp hp' := by
    rw [forcedLaw,integral_map (point_measurable P hm u j π x).aemeasurable
      hf.aestronglyMeasurable,← integral_indicator (alive_measurable P hm u j π x)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    cases h : chosen P u j π x z <;> simp [payoff,alive,point,Set.indicator,h]
  rw [hh]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => (finite_payoff P hm μA hp hp' u j π x hf hb n).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => payout_bound hb _ _
  · exact Eventually.of_forall fun z => tendsto_nhds_of_eventually_eq
      ((settles P u j π x z).mono fun _ h => congrArg (payoff f z.1) h)

end ScriptLaw

end
end PaperMath.Bridge
