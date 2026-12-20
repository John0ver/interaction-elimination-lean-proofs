module

public import PaperMath.Common.SensorPacket
public import PaperMath.Common.SensorIndependent

/-! F.6. Independent supplies of fresh primitive errors and coins reproduce the whole joint law of both private tapes and the actual menu noise. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open LocalParity MeasureTheory FiniteProductLaw TranscriptNoise Transcript.Protocol BSC
variable {ι I : Type*} {s : ℕ} [Fintype I]

abbrev Batch (T : I → Tool ι s) := ∀ i, Packet (T i)

variable (T : I → Tool ι s) (p : ι → ℝ)
def push (z : Batch T) (i : I) : Bool := virtual (T i) (z i)

def batchLaw (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) : Measure (Batch T) :=
  Measure.pi fun i => packetLaw (T i) p hs hp

instance batchProbability (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) :
    IsProbabilityMeasure (batchLaw T p hs hp) := by unfold batchLaw; infer_instance

theorem batch_map (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (q : I → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (he : ∀ i, q i = (T i).noise) :
    MeasurePreserving (push T) (batchLaw T p hs hp)
      (atomMeasure (vectorWeight q) (vectorWeight_nonneg h0 h1) (vectorWeight_sum q)) := by
  rw [← vector_identity q h0 h1]
  unfold batchLaw
  refine measurePreserving_pi (fun i => packetLaw (T i) p hs hp)
    (fun i => atomMeasure (matchingWeight (q i)) (response_weights (h0 i) (h1 i)).1
      (response_weights (h0 i) (h1 i)).2.1) (f := fun i => virtual (T i)) ?_
  intro i
  refine ⟨measurable_of_finite _,Measure.ext_of_singleton fun b => ?_⟩
  rw [packet_atom (T i) p hs hp,atomMeasure_singleton,he i]

abbrev Stream (T : I → Tool ι s) := ℕ → Batch T

def process (w : Stream T) : ℕ → I → Bool := fun k => push T (w k)

abbrev Trial (T : I → Tool ι s) (A E : Type*) := (A × E) × Stream T
def project {A E : Type*} : Trial T A E → Sample A E I := Prod.map id (process T)

def joint {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (μA : Measure A) (μE : Measure E) : Measure (Trial T A E) :=
  (μA.prod μE).prod (Measure.infinitePi fun _ : ℕ => batchLaw T p hs hp)

theorem joint_map {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
    (q : I → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (he : ∀ i, q i = (T i).noise) :
    MeasurePreserving (project T) (joint T p hs hp μA μE)
      (Transcript.Protocol.law μA μE h0 h1) :=
  (MeasurePreserving.id (μA.prod μE)).prod (across_time (batch_map T p hs hp q h0 h1 he))

end
end PaperMath.Sensors.Coupling
