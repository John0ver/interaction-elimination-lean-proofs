module

public import PaperMath.Common.TranscriptWeighted
public import PaperMath.Common.TranscriptMeasurability

/-! Averaging the pointwise comparison over independent private tapes.
All functions are integrated against their original laws. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open MeasureTheory Filter
open scoped Classical
variable {ι β T A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

/-- Only the compatibility event is averaged independently. In particular
this does not factor the probability of a later success. -/
theorem independent_expert_average (μA : Measure A) (μE : Measure E)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
    (f g : A × E → ℝ) (hf : Integrable f (μA.prod μE)) (hg : Integrable g (μA.prod μE))
    (hg0 : ∀ z, 0 ≤ g z) (C : Set E) (hc : MeasurableSet C)
    (h : ∀ a ex ey, ey ∈ C → f (a,ex) ≤ g (a,ey)) :
    μE.real C * (∫ z, f z ∂μA.prod μE) ≤ ∫ z, g z ∂μA.prod μE := by
  rw [integral_prod _ hf, integral_prod _ hg, ← integral_const_mul]
  apply integral_mono_ae (hf.integral_prod_left.const_mul _) hg.integral_prod_left
  filter_upwards [hf.prod_right_ae,hg.prod_right_ae] with a hfa hga
  let c := ∫ e, f (a,e) ∂μE
  have h' : ∀ ey ∈ C, c ≤ g (a,ey) := by
    intro ey he
    simpa [c] using integral_mono hfa (integrable_const (g (a,ey)))
      (show (fun e => f (a,e)) ≤ fun _ => g (a,ey) from fun e => h a e ey he)
  change μE.real C * c ≤ _
  rw [← smul_eq_mul, ← integral_indicator_const c hc]
  apply integral_mono ((integrable_const _).indicator hc) hga
  intro ey
  by_cases he : ey ∈ C
  · rw [Set.indicator_of_mem he]
    exact h' ey he
  · rw [Set.indicator_of_notMem he]
    exact hg0 _

section Integrals
variable [Fintype ι] [Countable β]
variable (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
variable {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

abbrev law := TranscriptNoise.masterLaw μA μE (TranscriptNoise.vectorWeight p)
  (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p)

theorem expectation_over_tapes {γ : Type*} (x : ι → Bool)
    (tree : A × E → QueryTree ι γ) (f : Option γ → ℝ) (hb : ∀ v, |f v| ≤ 1)
    (hm : Measurable (fun z : (A × E) × (ℕ → ι → Bool) =>
      f ((tree z.1).evaluate x z.2))) :
    Integrable (fun ae => (tree ae).mean p x f) (μA.prod μE) ∧
    (∫ ae, (tree ae).mean p x f ∂μA.prod μE) =
      ∫ z, f ((tree z.1).evaluate x z.2) ∂law μA μE hp hp' := by
  have hi : Integrable (fun z : (A × E) × (ℕ → ι → Bool) =>
      f ((tree z.1).evaluate x z.2)) (law μA μE hp hp') := by
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs] using hb ((tree z.1).evaluate x z.2))
  have heq : (fun ae => (tree ae).mean p x f) = fun ae =>
      ∫ w, f ((tree ae).evaluate x w)
        ∂TranscriptNoise.streamLaw (TranscriptNoise.vectorWeight p)
          (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p) := by
    funext ae
    simpa only [QueryTree.realizeStream_eq_evaluate,QueryTree.mean] using
      (QueryTree.realizeStream_integral hp hp' x (tree ae) f).symm
  rw [heq]
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

namespace Rules

theorem trace_expectation (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (t : T) (u : ℕ → β) (j n : ℕ) (x : ι → Bool)
    (f : Option (PrefixTrace ι β) → ℝ) (hb : ∀ v, |f v| ≤ 1) :
    Integrable (fun ae : A × E => (P.actualTrace ae.1 t ae.2 u j n [] []).mean p x f)
      (μA.prod μE) ∧
    (∫ ae, (P.actualTrace ae.1 t ae.2 u j n [] []).mean p x f ∂μA.prod μE) =
      ∫ z, f (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x) ∂law μA μE hp hp' := by
  apply expectation_over_tapes μA μE hp hp' x
    (fun ae => P.actualTrace ae.1 t ae.2 u j n [] []) f hb
  intro S _
  exact P.measurable_actualTrace_test (Ω := (A × E) × (ℕ → ι → Bool)) hm
    (fun z => z.1.1) (fun z => z.1.2) (by fun_prop) (by fun_prop)
    t u j x (fun v => f v ∈ S) n [] [] Prod.snd measurable_snd

theorem loss_expectation (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (t : T) (u : ℕ → β) (j n : ℕ) (x : ι → Bool) :
    Integrable (fun ae : A × E => (P.actual ae.1 t ae.2 u j n [] []).mean p x (prefixLoss (u j)))
      (μA.prod μE) ∧
    (∫ ae, (P.actual ae.1 t ae.2 u j n [] []).mean p x (prefixLoss (u j)) ∂μA.prod μE) =
      ∫ z, prefixLoss (u j) (P.finiteOutcome z.1.1 t z.1.2 u j n z.2 x) ∂law μA μE hp hp' := by
  apply expectation_over_tapes μA μE hp hp' x
    (fun ae => P.actual ae.1 t ae.2 u j n [] []) (prefixLoss (u j))
  · intro v
    rw [abs_of_nonneg (prefixLoss_nonneg _ _)]
    exact prefixLoss_le_one _ _
  intro S _
  exact P.measurable_actual_test (Ω := (A × E) × (ℕ → ι → Bool)) hm
    (fun z => z.1.1) (fun z => z.1.2) (by fun_prop) (by fun_prop)
    t u j x (fun v => prefixLoss (u j) v ∈ S) n [] [] Prod.snd measurable_snd

end Rules
end Integrals
end
end PaperMath.Transcript.Protocol
