module

public import PaperMath.Common.UninformedTransfer

/-! H.15 for the unbounded stopped history. Fix the prescribed
submission and stop strictly before its feedback. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol.Rules
noncomputable section
open MeasureTheory Filter
open scoped Classical Topology
variable {ι β T A E : Type*} [Fintype ι] [Countable β]
  [MeasurableSpace A] [MeasurableSpace E]
variable (P : Rules ι β T A E)
variable (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
  {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

theorem retained_limit (hm : P.MeasurablePolicy) (t : T) (u : ℕ → β) (j : ℕ)
    (x D : ι → Bool) :
    let μ := law μA μE hp hp'
    Tendsto (fun n => ∫ ae : A × E,
        (P.actualTrace ae.1 t ae.2 u j n [] []).mean p x (retained D (fun _ => True) (u j))
        ∂μA.prod μE) atTop
      (𝓝 (∫ z in P.eventualEvent t u j x (some (.chosen (u j))),
        (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true),
          P.successCalls t u j x z i) ∂μ)) := by
  let μ := law μA μE hp hp'
  let f := retained D (fun _ => True) (u j)
  have hf : ∀ b, (∀ H obs, b ≠ some (PrefixTrace.chosen (ι := ι) (u j) H obs)) →
      f b = 0 := by
    intro b h
    cases b with
    | none => rfl
    | some b =>
      cases b with
      | pending => rfl
      | chosen v H obs =>
        simp only [f,retained]
        apply ite_eq_right
        rintro ⟨hv,_⟩
        exact h H obs (by rw [hv])
  have hb : ∀ b, |f b| ≤ 1 := by
    intro b
    have h := retained_bounds D (fun _ => True) (u j) b
    rw [abs_of_nonneg h.1]
    exact h.2
  have hl := P.success_integral_limit hm μ t u j x f hf hb
  have he : (∫ z, f (P.successTrace t u j x z) ∂μ) =
      ∫ z in P.eventualEvent t u j x (some (.chosen (u j))),
        (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true),
          P.successCalls t u j x z i) ∂μ := by
    rw [← integral_indicator (P.measurableSet_eventualEvent hm t u j x _)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ P.eventualEvent t u j x (some (.chosen (u j)))
    · rw [Set.indicator_of_mem hz]
      obtain ⟨_,H,obs,_,he⟩ := P.successTrace_witness t u j x z hz
      simp [f,successCalls,he,successReads,retained,tally_eq_sum]
    · simp [successTrace,hz,f,retained]
  rw [he] at hl
  exact hl.congr' (Eventually.of_forall fun n =>
    (P.trace_expectation μA μE hp hp' hm t u j n x f hb).2.symm)

theorem stopped_choice (hm : P.MeasurablePolicy) (t : T) (u : ℕ → β) (j : ℕ)
    (x y D : ι → Bool) (hc : ∀ i, x i ≠ y i → D i = true)
    (h1 : ∀ i, 1/8 ≤ p i) (h2 : ∀ i, p i ≤ 3/8) :
    let μ := law μA μE hp hp'
    (∫ z in P.eventualEvent t u j x (some (.chosen (u j))),
        (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true),
          P.successCalls t u j x z i) ∂μ) ≤
      μ.real (P.eventualEvent t u j y (some (.chosen (u j)))) := by
  have h := P.retained_limit μA μE hp hp' hm t u j y (fun _ => false)
  simp only [Bool.false_eq_true,Finset.filter_false,Finset.sum_empty,pow_zero,
    setIntegral_const,smul_eq_mul,mul_one] at h
  apply le_of_tendsto_of_tendsto' (P.retained_limit μA μE hp hp' hm t u j x D) h
  intro n
  have hi (v B : ι → Bool) := (P.trace_expectation μA μE hp hp' hm t u j n v
    (retained B (fun _ => True) (u j)) (fun z => by
      obtain ⟨ha,hb⟩ := retained_bounds B (fun _ => True) (u j) z
      rw [abs_of_nonneg ha]; exact hb)).1
  apply integral_mono (hi _ _) (hi _ _)
  intro ae
  simpa only [tally,List.countP_nil,pow_zero,one_mul] using
    P.weighted_choice ae.1 t ae.2 u j n [] [] x y D hc h1 h2

end
end PaperMath.Transcript.Protocol.Rules
