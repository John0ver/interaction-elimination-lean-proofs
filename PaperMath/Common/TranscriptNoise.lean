module

public import PaperMath.Common.FiniteProductMeasure
public import PaperMath.Common.FiniteCoordinateLaw
public import PaperMath.Common.TranscriptLikelihood
public import Mathlib.Probability.Independence.InfinitePi

/-! A single actual infinite noise measure for all finite transcript truncations.
Its finite marginals are proved, not postulated as a consistency condition.
Original private tapes may be arbitrary probability spaces. -/

@[expose] public section
namespace PaperMath
namespace TranscriptNoise
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

section Stream
variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

def streamLaw (p : α → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1) : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ => FiniteProductLaw.atomMeasure p hp hs)

instance streamLaw_probability (p : α → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1) :
    IsProbabilityMeasure (streamLaw p hp hs) := by unfold streamLaw; infer_instance

def initialSegment (n : ℕ) (w : ℕ → α) : Fin n → α := fun i => w i.val

omit [Fintype α] [MeasurableSingletonClass α] in
@[fun_prop] theorem measurable_prefix (n : ℕ) : Measurable (initialSegment (α := α) n) := by
  unfold initialSegment
  fun_prop

omit [MeasurableSingletonClass α] in
/-- Exact finite marginal of the same infinite probability space. -/
theorem stream_prefix_map (p : α → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1) (n : ℕ) :
    (streamLaw p hp hs).map (initialSegment n) = FiniteProductLaw.pathMeasure p hp hs n := by
  unfold streamLaw initialSegment
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n => i.val) Fin.val_injective,
    Measure.infinitePi_eq_pi]
  rfl

theorem stream_cylinder (p : α → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1)
    (n : ℕ) (s : Set (Fin n → α)) :
    streamLaw p hp hs (initialSegment n ⁻¹' s) = FiniteProductLaw.pathMeasure p hp hs n s := by
  rw [← Measure.map_apply (measurable_prefix n) (Set.toFinite s).measurableSet,
    stream_prefix_map]

/-- Expectations of all finite transcript functionals agree with the existing
finite real-weight law, with no new probability assumption. -/
theorem integral_prefix (p : α → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1)
    (n : ℕ) (f : (Fin n → α) → ℝ) :
    (∫ w, f (initialSegment n w) ∂streamLaw p hp hs) = FiniteProductLaw.expect p f := by
  rw [← integral_map (measurable_prefix n).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, stream_prefix_map,
    FiniteProductLaw.integral_pathMeasure]

section Tapes
variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

/-- Original agent tape, original expert tape, and the infinite fresh-noise
stream are independent, and are sampled before any execution begins. -/
def masterLaw (μA : Measure A) (μE : Measure E)
    (p : α → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1) :
    Measure ((A × E) × (ℕ → α)) := (μA.prod μE).prod (streamLaw p hp hs)

instance masterLaw_probability (μA : Measure A) (μE : Measure E)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
    (p : α → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1) :
    IsProbabilityMeasure (masterLaw μA μE p hp hs) := by unfold masterLaw; infer_instance

omit [MeasurableSingletonClass α] in
/-- Infinite tapes are retained intact when restricting the observation stream. -/
theorem master_prefix_map (μA : Measure A) (μE : Measure E)
    (p : α → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1) (n : ℕ) :
    (masterLaw μA μE p hp hs).map (Prod.map id (initialSegment n)) =
      (μA.prod μE).prod (FiniteProductLaw.pathMeasure p hp hs n) := by
  rw [masterLaw, ← Measure.map_prod_map _ _ measurable_id (measurable_prefix n),
    Measure.map_id, stream_prefix_map]

omit [MeasurableSingletonClass α] in
/-- Exact joint cylinder law for arbitrary original private tapes. -/
theorem master_cylinder (μA : Measure A) (μE : Measure E)
    (p : α → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1) (n : ℕ)
    {s : Set ((A × E) × (Fin n → α))} (hsm : MeasurableSet s) :
    masterLaw μA μE p hp hs ((Prod.map id (initialSegment n)) ⁻¹' s) =
      ((μA.prod μE).prod (FiniteProductLaw.pathMeasure p hp hs n)) s := by
  rw [← Measure.map_apply (by fun_prop) hsm, master_prefix_map]

end Tapes
end Stream

section HeterogeneousNoise
variable {ι : Type*} [Fintype ι]

/-- One fresh vector of independent Bernoulli noise bits, with the source's
coordinate-specific parameters. Unqueried components are simply integrated. -/
def vectorWeight (p : ι → ℝ) : (ι → Bool) → ℝ :=
  FiniteCoordinateLaw.weight (fun i => BSC.matchingWeight (p i))

theorem vectorWeight_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (v : ι → Bool) : 0 ≤ vectorWeight p v :=
  FiniteCoordinateLaw.weight_nonneg (fun i => (BSC.response_weights (hp i) (hp' i)).1) v

theorem vectorWeight_sum (p : ι → ℝ) : ∑ v : ι → Bool, vectorWeight p v = 1 := by
  apply FiniteCoordinateLaw.weight_sum
  intro i
  simp [BSC.matchingWeight]

/-- A query of a selected coordinate sees exactly the genuine BSC response law.
The remaining coordinates of this noise vector contribute mass one. -/
theorem vectorWeight_response (p : ι → ℝ) (world : ι → Bool) (i : ι) (f : Bool → ℝ) :
    (∑ v : ι → Bool, vectorWeight p v * f (Bool.xor (world i) (v i))) =
      ∑ b : Bool, Transcript.responseMass (p i) (world i) b * f b := by
  have hs : ∀ i, ∑ b : Bool, BSC.matchingWeight (p i) b = 1 := by
    intro i; simp [BSC.matchingWeight]
  have h := FiniteCoordinateLaw.expect_coordinate (fun i => BSC.matchingWeight (p i)) hs i
    (fun b => f (Bool.xor (world i) b))
  change (∑ v : ι → Bool, vectorWeight p v * f (Bool.xor (world i) (v i))) = _ at h
  rw [h]
  cases world i <;> simp [Transcript.responseMass, BSC.matchingWeight]
  ring

end HeterogeneousNoise
end
end TranscriptNoise
end PaperMath

