module

public import PaperMath.Common.BridgeViewEntropy
public import PaperMath.Common.FiniteProductMeasure

/-! B.40–B.49. A finite conditional law of the full hidden input, its support, tower identity and pushforward to the current block. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy FiniteConditioning
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

open FiniteProductLaw

variable {α : Type*} (f : Word ι → α) (x : Word ι)

theorem fiber_mass : 0 < marginal prior f (f x) :=
  (prior_pos x).trans_le (mass_le_marginal (fun y => (prior_pos y).le) f x)

def law : Measure (Word ι) :=
  atomMeasure (conditional prior f id (f x)) (conditional_nonneg (fun y => (prior_pos y).le) _ _ _)
    (conditional_sum _ _ _ _ (fiber_mass f x).ne')

instance law_probability : IsProbabilityMeasure (law f x) := by unfold law; infer_instance

theorem atom (y : Word ι) :
    conditional prior f id (f x) y =
      (if f y = f x then prior y else 0) / marginal prior f (f x) := by
  unfold conditional
  congr 1
  unfold marginal
  rw [Finset.sum_eq_single y]
  · simp
  · intro u _ hu; simp [hu]
  · simp

theorem supported : ∀ᵐ y ∂law f x, f y = f x := by
  rw [ae_iff_of_countable]
  intro y hy
  by_contra h
  apply hy
  rw [law,atomMeasure_singleton,atom,ite_eq_right h,zero_div,ENNReal.ofReal_zero]

theorem integrate_law (g : Word ι → ℝ) :
    (∫ y, g y ∂law f x) = ∑ y, conditional prior f id (f x) y * g y :=
  integral_atomMeasure _ _ _ _

theorem tower [Fintype α] (g : Word ι → ℝ) :
    (∑ w, prior w * (∫ y, g y ∂law f w)) = ∑ w, prior w * g w := by
  simp only [integrate_law]
  exact (marginal_expect prior f (fun c => ∑ y, conditional prior f id c y * g y)).symm.trans
    (conditional_expect (fun y => (prior_pos y).le) f id (fun _ y => g y))

/-- Conditional root probabilities are the pushforward of the full-word
posterior, also for a nonatomic ambient tape distribution. -/
theorem law_dist (g : Word ι → β) :
    dist (law f x) g = conditional prior f g (f x) := by
  funext b
  have hm : MeasurableSet {y | g y = b} := Set.Finite.measurableSet (Set.toFinite _)
  rw [dist,← integral_indicator_one hm,integrate_law]
  simp only [atom]
  simp only [conditional,marginal,Set.indicator,Set.mem_ofPred_eq,Prod.mk.injEq]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hf : f y = f x <;> by_cases hg : g y = b <;> simp [hf,hg]

theorem conditional_same {p : Word ι → ℝ} (g : Word ι → β)
    (h : ∀ y, f y = f x → p y = prior y) :
    conditional p f g (f x) = conditional prior f g (f x) := by
  funext b
  unfold conditional marginal
  congr 1
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : f y = f x
    · rw [h y hy]
    · simp [hy]
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : f y = f x
    · rw [h y hy]
    · simp [hy]

end Opening
end ViewTest

end
end PaperMath.Bridge
