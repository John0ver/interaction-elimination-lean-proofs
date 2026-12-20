module

public import PaperMath.Common.BridgeScriptLaw

/-! B.15. A compatible expert either abandons or shares the forced answer. Both possibilities rule out success under the other world. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
  (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
  (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
  {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

include hm

theorem appendix_B15 (t : T) (u v : ℕ → β) (last j : ℕ) (hj : j ≤ last)
    (π : History β) (y : ι → Bool) (hpast : ∀ k, k < j → u k = v k) (hdiff : u j ≠ v j)
    (f : Record A ι β → ℝ) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (hz : ∀ r, r.2.value ≠ u j → f r = 0) :
    μE.real (compatible P π t) * (∫ r, f r ∂forcedLaw P μA hp hp' u j π y) ≤
      (law μA μE hp hp').real (P.eventualEvent t v last y (some (.chosen (v last))))ᶜ := by
  let S : Set (Record A ι β) := {r | r.2.value = u j}
  have hS : MeasurableSet S := answer_measurable (u j)
  have hi : (∫ r, f r ∂forcedLaw P μA hp hp' u j π y) ≤
      (forcedLaw P μA hp hp' u j π y).real S := by
    rw [← integral_indicator_one hS]
    apply integral_mono_of_nonneg (Eventually.of_forall fun r => (hb r).1)
      ((integrable_const (1:ℝ)).indicator hS)
    refine Eventually.of_forall fun r => ?_
    by_cases h : r ∈ S
    · rw [Set.indicator_of_mem h]
      exact (hb r).2
    · rw [Set.indicator_of_notMem h,hz r h]
  apply (mul_le_mul_of_nonneg_left hi measureReal_nonneg).trans
  rw [Measure.real,Measure.real,← ENNReal.toReal_mul,← smul_eq_mul,
    ← Measure.smul_apply,← appendix_B13 P hm μA μE hp hp' u j π y t,
    joint,Measure.map_apply (readout_measurable P hm u j π y) hS,
    Measure.restrict_apply ((readout_measurable P hm u j π y) hS)]
  refine measureReal_mono ?_
  rintro z ⟨hz',hc,ha⟩
  exact excludes P t u v last j hj π y hpast hdiff z hc ha hz'

end ScriptLaw

end
end PaperMath.Bridge
