module

public import PaperMath.Common.TranscriptNoise

/-! F.6. Pushforwards of independent observation vectors and streams, including arbitrary terminal events and integrable charges. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open MeasureTheory ProbabilityTheory FiniteProductLaw TranscriptNoise BSC


/-- The same observation transformation applied separately at every time
is measure preserving on the full infinite product. -/
theorem across_time {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (h : MeasurePreserving f μ ν) :
    MeasurePreserving (fun z : ℕ → α => fun j => f (z j))
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.infinitePi (fun _ : ℕ => ν)) := by
  let M := Measure.infinitePi (fun _ : ℕ => μ)
  let X : ℕ → (ℕ → α) → β := fun j z => f (z j)
  have hx : ∀ j, Measurable (X j) := fun j => h.measurable.comp (measurable_pi_apply j)
  have hi : iIndepFun X M :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => f) (fun _ => h.measurable)
  have hm (j : ℕ) : Measure.map (X j) M = ν := by
    change Measure.map (f ∘ fun z : ℕ → α => z j) M = ν
    rw [← Measure.map_map h.measurable (measurable_pi_apply j)]
    exact (congrArg (Measure.map f) (Measure.infinitePi_map_eval (fun _ : ℕ => μ) j)).trans h.map_eq
  refine ⟨Measurable.of_eval hx,?_⟩
  have hh := iIndepFun.map_fun_eq_infinitePi_map hx hi
  simpa only [hm] using hh

theorem vector_identity {I : Type*} [Fintype I] (p : I → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    Measure.pi (fun i => atomMeasure (matchingWeight (p i))
      (response_weights (h0 i) (h1 i)).1 (response_weights (h0 i) (h1 i)).2.1) =
    atomMeasure (vectorWeight p) (vectorWeight_nonneg h0 h1) (vectorWeight_sum p) := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.pi_singleton,atomMeasure_singleton]
  simp only [atomMeasure_singleton,vectorWeight,FiniteCoordinateLaw.weight]
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => (response_weights (h0 i) (h1 i)).1 (z i))).symm

theorem integral_transport {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (h : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (g ∘ f) μ ∧ (∫ a, g (f a) ∂μ) = ∫ b, g b ∂ν := by
  have hi : Integrable g (Measure.map f μ) := h.map_eq.symm ▸ hg
  refine ⟨hi.comp_measurable h.measurable,?_⟩
  rw [← integral_map h.measurable.aemeasurable hi.aestronglyMeasurable,h.map_eq]

theorem pull_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (h : MeasurePreserving f μ ν)
    {P : β → Prop} (hp : ∀ᵐ b ∂ν, P b) : ∀ᵐ a ∂μ, P (f a) := by
  exact h.quasiMeasurePreserving.ae hp

end
end PaperMath.Sensors.Coupling
