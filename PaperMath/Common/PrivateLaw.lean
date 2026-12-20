module

public import PaperMath.Common.PrivateMeasurable

/-! Move the independent expert tape into private randomness and retain the same noise stream. The projection preserves every integrable payoff. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]

variable (X : Experiment ι ρ A E m)

/-- The private agent tape carries both old independent tapes. The new
expert tape has one point. -/
def localExperiment : Experiment ι ρ (A × E) Unit m where
  M := X.M
  stage := X.stage
  P := rules X.P 0 (fun i => (X.stage i).val)
  privateA := X.privateA.prod X.privateE
  privateE := Measure.dirac ()
  probA := inferInstance
  probE := inferInstance
  u := X.u
  p := X.p
  low := X.low
  high := X.high
  measurable := measurable X.P 0 X.measurable _
  localQueries _ _ hi := of_decide_eq_true hi

abbrev old : Sample (A × E) Unit ι → Sample A E ι := Prod.map Prod.fst id

theorem preserves : MeasurePreserving old (localExperiment X).μ X.μ := by
  have h : MeasurePreserving Prod.fst
      ((X.privateA.prod X.privateE).prod (Measure.dirac ())) (X.privateA.prod X.privateE) :=
    measurePreserving_fst
  exact h.prod (MeasurePreserving.id X.noise)

theorem same_mean (f : Sample A E ι → ℝ) (hf : Integrable f X.μ) :
    Integrable (f ∘ old) (localExperiment X).μ ∧
    (∫ z, f (old z) ∂(localExperiment X).μ) = (∫ z, f z ∂X.μ) := by
  have h := preserves X
  refine ⟨h.integrable_comp_of_integrable hf,?_⟩
  have hm : AEStronglyMeasurable f (Measure.map old (localExperiment X).μ) := by
    rw [h.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map h.measurable.aemeasurable hm,h.map_eq]

theorem lift_ae {p : Sample A E ι → Prop} (h : ∀ᵐ z ∂X.μ, p z) :
    ∀ᵐ z ∂(localExperiment X).μ, p (old z) :=
  (preserves X).quasiMeasurePreserving.ae h

end
end PaperMath.Bridge.Private
