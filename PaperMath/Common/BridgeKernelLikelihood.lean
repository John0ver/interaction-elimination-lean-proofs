module

public import PaperMath.Common.BridgeKernelChoice

/-! B.8. The infinite-horizon probability of the specified answer dominates the tilted mass of successful prefixes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace Residual

variable {ι β T A E : Type*} [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
  (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
  (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
  {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

variable (t : T) (u : ℕ → β) (j : ℕ) (x y D : ι → Bool)

omit [MeasurableSpace A] [MeasurableSpace E] [Countable β] [Fintype ι] in
theorem keep_bound (v : Option (PrefixTrace ι β)) : |keep D (u j) v| ≤ 1 := by
  have h := retained_bounds D (fun _ => True) (u j) v
  exact (abs_of_nonneg h.1).le.trans h.2

include hm

theorem prefix_limit :
    Tendsto (fun n => ∫ z, keep D (u j) (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x)
        ∂law μA μE hp hp') atTop
      (nhds (∫ z in P.eventualEvent t u j x (some (.chosen (u j))),
        (1/7:ℝ)^tally D (successReads (P.successTrace t u j x z)) ∂law μA μE hp hp')) := by
  have hf : ∀ v, (∀ H obs, v ≠ some (PrefixTrace.chosen (ι := ι) (u j) H obs)) →
      keep D (u j) v = 0 := by
    rintro (_|(_|⟨b,H,o⟩)) h
    · rfl
    · rfl
    exact ite_eq_right fun hh => h H o (by rw [hh.1])
  have h := P.success_integral_limit hm (law μA μE hp hp') t u j x _ hf (keep_bound u j D)
  have he : (fun z => keep D (u j) (P.successTrace t u j x z)) =
      (P.eventualEvent t u j x (some (.chosen (u j)))).indicator
        (fun z => (1/7:ℝ)^tally D (successReads (P.successTrace t u j x z))) := by
    funext z
    by_cases hz : z ∈ P.eventualEvent t u j x (some (.chosen (u j)))
    · rw [Set.indicator_of_mem hz]
      obtain ⟨_,H,o,_,ht⟩ := P.successTrace_witness t u j x z hz
      simp [ht,keep,retained,successReads]
    · simp [Rules.successTrace,hz,keep,retained]
  rw [he,integral_indicator (P.measurableSet_eventualEvent hm _ _ _ _ _)] at h
  exact h

theorem choice_lower (hc : P.Covers j x y D)
    (hl : ∀ i, 1/8 ≤ p i) (hh : ∀ i, p i ≤ 3/8) :
    (∫ z in P.eventualEvent t u j x (some (.chosen (u j))),
      (1/7:ℝ)^tally D (successReads (P.successTrace t u j x z)) ∂law μA μE hp hp') ≤
      (law μA μE hp hp').real (P.eventualEvent t u j y (some (.chosen (u j)))) := by
  have h := prefix_limit P hm μA μE hp hp' t u j y (fun _ => false)
  simp only [tally,List.countP_false,Function.const_apply,pow_zero,setIntegral_const,smul_eq_mul,mul_one] at h
  apply le_of_tendsto_of_tendsto' (prefix_limit P hm μA μE hp hp' t u j x D) h
  intro n
  have h1 := P.trace_expectation μA μE hp hp' hm t u j n x _ (keep_bound u j D)
  have h2 := P.trace_expectation μA μE hp hp' hm t u j n y _ (keep_bound u j (fun _ => false))
  rw [← h1.2,← h2.2]
  apply integral_mono h1.1 h2.1
  intro z
  have hv := stage_finite P z.1 t z.2 u j x y D hc hl hh n [] [] (by simp [completed])
  simp only [tally,List.countP_nil,pow_zero,one_mul] at hv
  exact hv

end Residual

end
end PaperMath.Bridge
