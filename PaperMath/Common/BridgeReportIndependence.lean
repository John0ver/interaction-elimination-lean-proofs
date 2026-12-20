module

public import PaperMath.Common.BridgeReportAverage

/-! H.4–H.7. Independence of the agent tape at every finite measurable partition. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {U : Type*} [Fintype U] (S : Statistic A m U)

theorem rate_nonneg : 0 ≤ rate X S := by
  have h := weighted_le (mix_nn X S) (mix_sum X S) (message X S) Prod.snd
  exact div_nonneg (sub_nonneg.mpr h) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

/-- Any statistic that uses only the private agent tape has zero information. -/
theorem agent_only
    (ht : ∀ a j B, S.read a j B = S.read a none []) : rate X S = 0 := by
  have hz (z : Sample A E ι) : rowH X S z = 0 := by
    apply finiteEntropy_eq_zero_of_singleton_support _ (S.read z.1.1 none [])
    · exact (marginal_sum prior _).trans prior_sum
    intro u hu
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right fun h => hu (h.symm.trans (ht _ _ _))
  apply le_antisymm _ (rate_nonneg X S)
  have h := rate_le_frozen X S
  simpa only [hz,integral_zero,zero_div] using h

end Report

end
end PaperMath.Bridge
