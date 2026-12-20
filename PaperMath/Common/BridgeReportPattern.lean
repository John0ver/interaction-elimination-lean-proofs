module

public import PaperMath.Common.BridgeReportEstimator

/-! H.5–H.7. The finite experiment induced by any finite observation of the analytic record. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {U : Type*} (S : Statistic A m U)

/-- Evaluate this observation on all possible inputs while freezing the tapes.
No tape is assumed finite or atomic. -/
def pattern (z : Sample A E ι) (x : Word ι) :=
  (flag X x z,observe X S x z)

abbrev Tables := ↥(Set.range (pattern X S))

def table (z : Sample A E ι) : Tables X S := ⟨pattern X S z,z,rfl⟩

theorem table_measurable (t : Tables X S) :
    MeasurableSet {z | table X S z = t} := by
  have he : {z | table X S z = t} = ⋂ x : Word ι,
      {z | flag X x z = (t.val x).1} ∩ {z | observe X S x z = (t.val x).2} := by
    ext z
    simp [Set.mem_iInter,table,Subtype.ext_iff,funext_iff,pattern,Prod.ext_iff]
  rw [he]
  exact MeasurableSet.iInter fun x =>
    (flag_measurable X x _).inter (observe_measurable X S x _)

def prob (t : Tables X S) := ViewTest.dist X.μ (table X S) t

theorem prob_nn (t : Tables X S) : 0 ≤ prob X S t := measureReal_nonneg

variable [Fintype U]

theorem prob_sum : ∑ t, prob X S t = 1 :=
  ViewTest.dist_sum (table X S) (table_measurable X S)

theorem prob_integral (F : Tables X S → ℝ) :
    Integrable (fun z => F (table X S z)) X.μ ∧
      (∑ t, prob X S t * F t) = ∫ z, F (table X S z) ∂X.μ := by
  let f := fun t => {z | table X S z = t}.indicator fun _ => F t
  have hi (t) : Integrable (f t) X.μ :=
    (integrable_const _).indicator (table_measurable X S t)
  have hp (t) : prob X S t * F t = ∫ z, f t z ∂X.μ := by
    unfold f
    rw [integral_indicator (table_measurable X S t),
      setIntegral_const,smul_eq_mul]
    rfl
  have he : (fun z => F (table X S z)) = fun z => ∑ t, f t z := by
    funext z
    rw [Finset.sum_eq_single (table X S z)]
    · simp [f]
    · intro t _ ht
      simp [f,Ne.symm ht]
    · simp
  rw [he]
  refine ⟨integrable_finsetSum _ (fun t _ => hi t),?_⟩
  rw [integral_finsetSum _ (fun t _ => hi t)]
  exact Finset.sum_congr rfl (fun t _ => hp t)

end Report

end
end PaperMath.Bridge
