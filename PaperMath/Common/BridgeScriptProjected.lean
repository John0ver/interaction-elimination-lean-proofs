module

public import PaperMath.Common.BridgeScriptLikelihood

/-! B.16. One density for all comparison worlds. The tilted integral equals the actual changed-coordinate count integral. -/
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

omit [IsProbabilityMeasure μA] [IsProbabilityMeasure μE] in
theorem projection_integral (t : T) (u : ℕ → β) (last j : ℕ) (hj : j ≤ last)
    (s : List SignatureEvent) (π : History β) (hd : P.decodePrefix u j [] s = some π)
    (x D : ι → Bool) (hD : P.EndsAt j D) :
    (∫ r, discount D r ∂signed P μA μE hp hp' u j π x t last s) =
      ∫ z in P.successWithSignature t u last x s,
        (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true),
          P.successCalls t u last x z i) ∂law μA μE hp hp' := by
  rw [signed,joint,integral_map (readout_measurable P hm u j π x).aemeasurable
    (discount_measurable D).aestronglyMeasurable]
  apply setIntegral_congr_fun (P.measurableSet_successWithSignature hm t u last x s)
  intro z hz
  have ht := (project P t u last j hj s π hd x D hD z hz).2.2.2
  simp only [discount,ht,tally_eq_sum,Rules.successCalls]

theorem appendix_B16 (t : T) (u : ℕ → β) (last j : ℕ) (hj : j ≤ last)
    (s : List SignatureEvent) (π : History β) (hd : P.decodePrefix u j [] s = some π)
    (x : ι → Bool) (hl : ∀ i, 1/8 ≤ p i) (hh : ∀ i, p i ≤ 3/8) :
    ∃ f : Record A ι β → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r, r.2.value ≠ u j → f r = 0) ∧
      ∀ y D, P.Covers j x y D → P.EndsAt j D →
        (∫ r, tilt D f r ∂forcedLaw P μA hp hp' u j π x) =
          (∫ z in P.successWithSignature t u last x s,
            (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true),
              P.successCalls t u last x z i) ∂law μA μE hp hp') ∧
        (∫ r, tilt D f r ∂forcedLaw P μA hp hp' u j π x) ≤
          ∫ r, f r ∂forcedLaw P μA hp hp' u j π y := by
  obtain ⟨f,hf,hb,hz,he⟩ := density P hm μA μE hp hp' u j π x t last s hj hd
  refine ⟨f,hf,hb,hz,fun y D hc hD => ⟨?_,likelihood P hm μA hp hp' u j π x y D hc hl hh hf hb⟩⟩
  rw [← projection_integral P hm μA μE hp hp' t u last j hj s π hd x D hD,← he]
  exact integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)



theorem signed_comparison (tx ty : T) (u v : ℕ → β) (last j : ℕ) (hj : j ≤ last)
    (x y D : ι → Bool) (s : List SignatureEvent)
    (hprev : ∀ k, k < j → u k = v k) (hdiff : u j ≠ v j)
    (hc : P.Covers j x y D) (hD : P.EndsAt j D)
    (hl : ∀ i, 1/8 ≤ p i) (hh : ∀ i, p i ≤ 3/8) :
    P.alpha μE u j s ty *
      (∫ z in P.successWithSignature tx u last x s,
        (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true),
          P.successCalls tx u last x z i) ∂law μA μE hp hp') ≤
        (law μA μE hp hp').real (P.eventualEvent ty v last y (some (.chosen (v last))))ᶜ := by
  rw [Rules.alpha]
  cases hd : P.decodePrefix u j [] s with
  | none =>
    simp only [zero_mul]
    exact measureReal_nonneg
  | some π =>
    obtain ⟨f,_,hb,hz,h⟩ := appendix_B16 P hm μA μE hp hp' tx u last j hj s π hd x hl hh
    obtain ⟨he,hle⟩ := h y D hc hD
    rw [← he]
    exact (mul_le_mul_of_nonneg_left hle measureReal_nonneg).trans
      (appendix_B15 P hm μA μE hp hp' ty u v last j hj π y hprev hdiff f hb hz)

end ScriptLaw

end
end PaperMath.Bridge
