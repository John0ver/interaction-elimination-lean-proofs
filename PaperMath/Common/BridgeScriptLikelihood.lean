module

public import PaperMath.Common.BridgeScriptIntegration
public import PaperMath.Common.BridgeScriptFailure
public import PaperMath.Common.BridgeScriptDomination

/-! B.16. Integrate every private agent tape and use bounded convergence on all finite forced submissions. -/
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
theorem tilt_bound (D : ι → Bool) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (r) :
    0 ≤ tilt D f r ∧ tilt D f r ≤ 1 := by
  have h : 0 ≤ discount D r := by unfold discount; positivity
  exact ⟨mul_nonneg h (hf r).1,(mul_le_of_le_one_left (hf r).1
    (show discount D r ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))).trans (hf r).2⟩

theorem discount_measurable (D : ι → Bool) :
    Measurable (discount D : Record A ι β → ℝ) :=
  (measurable_of_countable (fun r : Note ι β => (1/7:ℝ)^tally D r.reads)).comp measurable_snd

open TranscriptNoise
variable (u : ℕ → β) (j : ℕ) (π : History β)

omit [Countable β] [MeasurableSpace E] [MeasurableSpace A] in
theorem integrate_trial (x : ι → Bool) (n : ℕ) (a : A) (g : Record A ι β → ℝ) :
    (∫ w, payoff g a (trial P u j π x n (a,w))
      ∂streamLaw (vectorWeight p) (vectorWeight_nonneg hp hp') (vectorWeight_sum p)) =
    ((shadow P (reply π)).actualTrace a () () u j n [] []).mean p x (reward π g a) := by
  simpa only [realizeStream_eq_evaluate,mean,reward,trial,Rules.finiteTrace] using
    (realizeStream_integral hp hp' x ((shadow P (reply π)).actualTrace a () () u j n [] [])
      (reward π g a))

include hm

theorem likelihood (x y D : ι → Bool) (hc : P.Covers j x y D)
    (hl : ∀ i, 1/8 ≤ p i) (hh : ∀ i, p i ≤ 3/8)
    (hf : Measurable f) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    (∫ r, tilt D f r ∂forcedLaw P μA hp hp' u j π x) ≤
      ∫ r, f r ∂forcedLaw P μA hp hp' u j π y := by
  have ht : Measurable (tilt D f) := (discount_measurable D).mul hf
  have hs := tilt_bound D hb
  apply le_of_tendsto_of_tendsto' (payoff_limit P hm μA hp hp' u j π x ht hs)
    (payoff_limit P hm μA hp hp' u j π y hf hb)
  intro n
  have h1 := finite_payoff P hm μA hp hp' u j π x ht hs n
  have h2 := finite_payoff P hm μA hp hp' u j π y hf hb n
  rw [integral_prod _ h1,integral_prod _ h2]
  apply integral_mono h1.integral_prod_left h2.integral_prod_left
  intro a
  change (∫ w, payoff (tilt D f) a (trial P u j π x n (a,w)) ∂_) ≤
    ∫ w, payoff f a (trial P u j π y n (a,w)) ∂_
  rw [integrate_trial P hp hp',integrate_trial P hp hp']
  simpa only [tally,List.countP_nil,pow_zero,one_mul] using
    finite_tilt (shadow P (reply π)) a () () u j π x y D hc hl hh f
      (fun r => (hb r).1) n [] [] (by simp [completed])

end ScriptLaw

end
end PaperMath.Bridge
