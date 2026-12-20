module

public import PaperMath.Common.BridgeStops
public import PaperMath.Common.BridgeMean
public import PaperMath.Common.BridgeMix

/-! Every observable of the absorbed path uses a finite noise prefix. Its expectation is the finite game value under the same private tape law. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory
variable {ι β T A : Type*}

variable [Fintype ι] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype ι] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem factors (x : ι → Bool) (tree : A → QueryTree ι β) :
    ∃ N : ℕ, ∃ g : A × (Fin N → ι → Bool) → Option β, ∀ z : Sample A Unit ι,
      (tree z.1.1).evaluate x z.2 = g (z.1.1,TranscriptNoise.initialSegment N z.2) := by
  obtain ⟨N,hN⟩ := Finite.exists_le (fun a => (tree a).depth)
  exact ⟨N,fun v => QueryTree.realizeFinite x N (tree v.1) v.2,
    fun z => (QueryTree.realizeFinite_eq_evaluate _ _ _ (hN z.1.1) _).symm⟩

theorem measurable_run {Y : Type*} [MeasurableSpace Y] (x : ι → Bool)
    (tree : A → QueryTree ι β) (f : Option β → Y) :
    Measurable (fun z : Sample A Unit ι => f ((tree z.1.1).evaluate x z.2)) := by
  obtain ⟨N,g,hg⟩ := factors x tree
  simp only [hg]
  exact (measurable_of_finite (fun v => f (g v))).comp
    ((measurable_fst.comp measurable_fst).prodMk ((TranscriptNoise.measurable_prefix N).comp measurable_snd))

theorem integrable_run (μ : Measure (Sample A Unit ι)) [IsFiniteMeasure μ] (x : ι → Bool)
    (tree : A → QueryTree ι β) (f : Option β → ℝ) :
    Integrable (fun z : Sample A Unit ι => f ((tree z.1.1).evaluate x z.2)) μ := by
  obtain ⟨N,g,hg⟩ := factors x tree
  obtain ⟨M,hM⟩ := Finite.exists_le (fun v => ‖f (g v)‖)
  exact Integrable.of_bound (measurable_run x tree f).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun z => by rw [hg]; exact hM _)

theorem exact_mean (μ : Measure A) [IsProbabilityMeasure μ] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) (x : ι → Bool)
    (tree : A → QueryTree ι β) (f : Option β → ℝ) :
    (∫ z, f ((tree z.1.1).evaluate x z.2) ∂law μ (Measure.dirac ()) hp hu) =
      ∫ a, (tree a).mean p x f ∂μ := by
  have ht := master_realization_integral μ (Measure.dirac ()) hp hu x
    (fun a _ => tree a) (fun _ _ => f) (by
      simp only [QueryTree.realizeStream_eq_evaluate]
      exact integrable_run _ x tree f)
  simp only [QueryTree.realizeStream_eq_evaluate] at ht
  refine ht.trans ?_
  change (∫ z, (tree z.1).mean p x f ∂μ.prod (Measure.dirac ())) = _
  rw [integral_fun_fst (fun a => (tree a).mean p x f)]
  simp

namespace Lesson
variable (D : Lesson ι β T A)

theorem outcome_avg (μ : Measure A) [IsProbabilityMeasure μ] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) (t : T) (truth : ℕ → β) (x : ι → Bool)
    (f : Bool → ℕ → ℝ) :
    (∫ z, f (D.outcome t truth x z).2 (D.outcome t truth x z).1.length
      ∂law μ (Measure.dirac ()) hp hu) =
      ∫ a, (D.plan a (D.send t)).avg p x truth 0 f ∂μ := by
  refine (exact_mean μ hp hu x (fun a => (D.plan a (D.send t)).track truth 0 [])
    (Script.payoff f)).trans ?_
  simp only [Script.track_initial]

end Lesson

end
end PaperMath.Bridge
