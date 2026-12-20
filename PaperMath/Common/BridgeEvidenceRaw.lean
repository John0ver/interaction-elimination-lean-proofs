module

public import PaperMath.Common.SensorClasses
public import PaperMath.Common.EvidenceBasis

/-! Actual classes for primitive sensors that read a public invertible basis while submissions and the expert record stay in the original task coordinates. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Coordinates

/- Raw coordinates are submitted and the expert sees the original matrix
record. The sensor at i observes coordinate i of the transformed world,
with the same public noise parameter. -/
variable {W : Workflow ι ρ m} (T : Evidence.Basis W.stage)

structure Raw (W : Workflow ι ρ m) (T : Evidence.Basis W.stage) (f : Profile ι) where
  A : Type
  E : Type
  [spaceA : MeasurableSpace A]
  [spaceE : MeasurableSpace E]
  X : Bool → Sensors.Experiment ι ρ ι A E m
  matrix : ∀ b, (X b).M = W.M
  stage : ∀ b, (X b).stage = W.stage
  slots : ∀ b, (X b).slot = W.stage
  noise : ∀ b, (X b).p = W.p
  data : ∀ b x, (X b).data x = observedBits (Evidence.basisMap T x)
  bit : ∀ b, (X b).u = b
  parser : ∀ b, (X b).P.parser = (X false).P.parser
  allowed : ∀ b, (X b).P.allowed = (X false).P.allowed
  expert : ∀ b, (X b).P.expertBit = (X false).P.expertBit
  abandonment : ∀ b, (X b).P.expertAbandons = (X false).P.expertAbandons
  tapeA : ∀ b, (X b).privateA = (X false).privateA
  tapeE : ∀ b, (X b).privateE = (X false).privateE
  reliable : ∀ b, (X b).Reliable W.δ
  C : ∀ b, (X b).Ledger
  ends : ∀ b x, ∀ᵐ z ∂(X b).μ, ∃ H, Sensors.endpoint (C b) x z H
  integrable : ∀ b x, Integrable ((C b).bill W.w W.γ x) (X b).μ
  actual : ∀ b x, (∫ z, (C b).bill W.w W.γ x z ∂(X b).μ) = f x b

attribute [instance] Raw.spaceA Raw.spaceE

variable {T}

namespace Raw
variable {f : Profile ι} (P : Raw W T f)

def initialAt (leaf : List Bool → Prop) : Prop :=
  ∀ b a H r, Bridge.AtLeaf (leaf (paidWord H)) ((P.X b).P.agent a H r)

def initial : Prop := ∃ leaf, P.initialAt leaf

structure Linear (P : Raw W T f) where
  index : Type
  [finite : Fintype index]
  S : Matrix index ι (ZMod 2)
  legal : rowSpace S ≤ rowSpace W.M
  labels : ∀ b, (P.X b).LabelBits S
  code : ∀ b, Sensors.Experiment.InitialEncoding (P.C b) S
  phase : ∀ b, P.initialAt (code b).leaf
  emitted : ∀ b x, ∀ᵐ z ∂(P.X b).μ, ∃ H, Sensors.endpoint (P.C b) x z H ∧
    (code b).emit z.1 x = if (code b).leaf (paidWord H) then some (paidWord H) else none


end Raw

def raw (W : Workflow ι ρ m) (T : Evidence.Basis W.stage) : Classes ι where
  ongoing := {f | Nonempty (Raw W T f)}
  initial := {f | ∃ P : Raw W T f, P.initial}
  linear := {f | ∃ P : Raw W T f, Nonempty P.Linear}
  initial_ongoing := by rintro f ⟨P,_⟩; exact ⟨P⟩
  linear_initial := by rintro f ⟨P,⟨Q⟩⟩; exact ⟨P,_,Q.phase false⟩

end Coordinates

end
end PaperMath.Bridge
