module

public import PaperMath.Common.BridgeReportFreezing
public import PaperMath.Common.BridgeReportRate

/-! H.7. Integrate the entropy with tapes fixed, and compare to both the information and the unconditional entropy. -/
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

def rowH (z : Sample A E ι) :=
  finiteEntropy (marginal prior (fun x => observe X S x z))

def totalH := finiteEntropy (marginal (mix X S) (message X S))

theorem rowH_integral :
    Integrable (rowH X S) X.μ ∧
    weighted (mix X S) Prod.fst (message X S) = ∫ z, rowH X S z ∂X.μ := by
  rw [mix,law_weighted _ _ prior_sum]
  exact prob_integral X S (fun t =>
    finiteEntropy (marginal prior (fun x => message X S (t,x))))

theorem rowH_nn (z : Sample A E ι) : 0 ≤ rowH X S z := by
  let f := fun x => observe X S x z
  have hp (u) := marginal_nonneg (fun x : Word ι => (prior_pos x).le) f u
  have hs := (marginal_sum prior f).trans prior_sum
  exact Finset.sum_nonneg fun u _ => Real.negMulLog_nonneg (hp u)
    ((Finset.single_le_sum (f := marginal prior f) (fun v _ => hp v)
      (Finset.mem_univ u)).trans hs.le)

theorem rate_le_frozen :
    rate X S ≤ (∫ z, rowH X S z ∂X.μ) / Real.log 2 := by
  rw [← (rowH_integral X S).2,mix,law_weighted _ _ prior_sum]
  exact freeze_bound (fun x => (prior_pos x).le) prior_sum (prob_nn X S)
    (prob_sum X S) (message X S)

theorem frozen_le_total :
    (∫ z, rowH X S z ∂X.μ) ≤ totalH X S := by
  rw [← (rowH_integral X S).2]
  exact weighted_le (mix_nn X S) (mix_sum X S) Prod.fst (message X S)

def signal (A : Type*) [MeasurableSpace A] (m : ℕ) : Statistic A m (Option (Fin m)) where
  read _ j _ := j
  fibers j _ u := by by_cases h : j = u <;> simp [h]

theorem signal_total :
    totalH X (signal A m) = finiteEntropy (Acquisition.report (failureLaw X)) :=
  by
    have h : message X (signal A m) = event X (signal A m) := by
      funext y
      rcases y with ⟨⟨_,z,rfl⟩,x⟩
      rfl
    rw [totalH,h,mix_event]

end Report

end
end PaperMath.Bridge
