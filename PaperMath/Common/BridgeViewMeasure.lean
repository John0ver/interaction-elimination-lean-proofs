module

public import PaperMath.Common.BridgeViewTable
public import PaperMath.Common.BridgeViewEntropyBits

/-! A finite measure of reached openings. Fubini recovers the weighted sum over stages and inputs. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy FiniteProductLaw
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

abbrev Point (A E ι : Type*) (m : ℕ) := Sample A E ι × Fin m × Word ι

def indices (ι : Type*) [Fintype ι] (m : ℕ) : Measure (Fin m × Word ι) :=
  Measure.count.prod (atomMeasure prior (fun x => (prior_pos x).le) prior_sum)

instance finite_indices : IsFiniteMeasure (indices ι m) := by unfold indices; infer_instance

def reached : Set (Point A E ι m) :=
  {v | (arrival X v.1 v.2.2 v.2.1.val).isSome = true}

theorem reached_measurable : MeasurableSet (reached X) := by
  let b := fun v : Point A E ι m => (arrival X v.1 v.2.2 v.2.1.val).isSome
  have hm : Measurable b := by
    apply measurable_from_prod_countable_left
    intro y s _
    exact arrival_measurable X y.2 y.1.val (fun a => a.isSome ∈ s)
  exact hm (measurableSet_singleton true)

/-- Counting measure on reached stages, with the probability of the
hidden word and the original (possibly nonatomic) tapes. -/
def views : Measure (Point A E ι m) := (X.μ.prod (indices ι m)).restrict (reached X)

instance views_finite : IsFiniteMeasure (views X) := by unfold views; infer_instance

variable (f : Point A E ι m → ℝ)

def mix (z : Sample A E ι) := ∑ j, ∑ x, weight X z j x * f (z,j,x)

theorem mix_eq : mix X f = fun z =>
    ∫ u, (reached X).indicator f (z,u) ∂indices ι m := by
  funext z
  rw [indices,integral_prod _ Integrable.of_finite,integral_count]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_atomMeasure]
  apply Finset.sum_congr rfl
  intro x _
  simp only [weight,Set.indicator,reached,Set.mem_ofPred_eq]
  by_cases h : (arrival X z x j.val).isSome = true <;> simp [h]

theorem mix_integrable (hi : Integrable f (views X)) : Integrable (mix X f) X.μ := by
  rw [mix_eq]
  exact ((integrable_indicator_iff (reached_measurable X)).mpr
    (show IntegrableOn f (reached X) (X.μ.prod (indices ι m)) from hi)).integral_prod_left

theorem integral_views (hi : Integrable f (views X)) :
    (∫ v, f v ∂views X) = ∫ z, mix X f z ∂X.μ := by
  rw [mix_eq,views,← integral_indicator (reached_measurable X)]
  exact integral_prod _ ((integrable_indicator_iff (reached_measurable X)).mpr hi)

theorem weight_le (z : Sample A E ι) (j : Fin m) (x : Word ι) :
    0 ≤ weight X z j x ∧ weight X z j x ≤ prior x := by
  unfold weight
  split <;> exact ⟨by first | exact (prior_pos _).le | exact le_rfl,
    by first | exact (prior_pos _).le | exact le_rfl⟩

theorem views_mass : (views X).real Set.univ ≤ (m : ℝ) := by
  have hi : Integrable (fun _ => (1:ℝ)) (views X) := integrable_const _
  have h := integral_views X _ hi
  rw [integral_const,smul_eq_mul,mul_one] at h
  rw [h]
  apply (integral_mono (mix_integrable X _ hi) (integrable_const (m:ℝ)) ?_).trans_eq
  · rw [integral_const,probReal_univ,one_smul]
  intro z
  apply le_trans (b := ∑ _j : Fin m, ∑ x : Word ι, prior x)
  · exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => by
      simp only [mul_one]; exact (weight_le X z j x).2
  · simp [prior_sum]

variable (hb : ∀ j, stageWidth X.stage j ≤ 4)

def realized (v : Point A E ι m) := slice X v.1 v.2.1 v.2.2 (hb v.2.1)

end Opening
end ViewTest

end
end PaperMath.Bridge
