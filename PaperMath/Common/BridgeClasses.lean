module

public import PaperMath.Common.BridgePath

/-! Definition 2.1 on actual transcripts. The same public parser, expert and independent distributions serve both private bits. Every charged ledger ends at an actual stopping event almost surely. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees MeasureTheory
variable {ι ρ β : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

def AtLeaf (q : Prop) : AgentAction ι β → Prop
  | .query _ | .submit _ => q
  | .sendBit _ | .takeExpertBit => ¬ q
  | .abandon | .stall => True

def endpoint {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {X : Experiment ι ρ A E m} (C : X.Ledger) (x : ι → ZMod 2)
    (z : Sample A E ι) (H : History (BlockAnswer ι)) : Prop :=
  paidLength H = C.paid x z ∧
  ∃ n, Path.stop (observedBits x) X.P z.1.1 (X.M.mulVec x) z.1.2 (X.answer x)
    (m-1) n [] [] z.2 = some (H,C.reads x z)

structure Model (W : Workflow ι ρ m) (f : Profile ι) where
  A : Type
  E : Type
  [spaceA : MeasurableSpace A]
  [spaceE : MeasurableSpace E]
  X : Bool → Experiment ι ρ A E m
  matrix : ∀ b, (X b).M = W.M
  stage : ∀ b, (X b).stage = W.stage
  noise : ∀ b, (X b).p = W.p
  bit : ∀ b, (X b).u = b
  parser : ∀ b, (X b).P.parser = (X false).P.parser
  allowed : ∀ b, (X b).P.allowed = (X false).P.allowed
  expert : ∀ b, (X b).P.expertBit = (X false).P.expertBit
  abandonment : ∀ b, (X b).P.expertAbandons = (X false).P.expertAbandons
  tapeA : ∀ b, (X b).privateA = (X false).privateA
  tapeE : ∀ b, (X b).privateE = (X false).privateE
  reliable : ∀ b, (X b).Reliable W.δ
  C : ∀ b, (X b).Ledger
  ends : ∀ b x, ∀ᵐ z ∂(X b).μ, ∃ H, endpoint (C b) x z H
  integrable : ∀ b x, Integrable ((C b).fee W.w W.γ x) (X b).μ
  actual : ∀ b x, (∫ z, (C b).fee W.w W.γ x z ∂(X b).μ) = f x b

attribute [instance] Model.spaceA Model.spaceE

namespace Model
variable {f : Profile ι} (P : Model W f)

def initialAt (leaf : List Bool → Prop) : Prop :=
  ∀ b a H r, AtLeaf (leaf (paidWord H)) ((P.X b).P.agent a H r)

def initial : Prop := ∃ leaf, P.initialAt leaf

structure Linear (P : Model W f) where
  index : Type
  [finite : Fintype index]
  S : Matrix index ι (ZMod 2)
  legal : rowSpace S ≤ rowSpace W.M
  labels : ∀ b, (P.X b).LabelBits S
  code : ∀ b, Experiment.InitialEncoding (P.C b) S
  phase : ∀ b, P.initialAt (code b).leaf
  emitted : ∀ b x, ∀ᵐ z ∂(P.X b).μ, ∃ H, endpoint (P.C b) x z H ∧
    (code b).emit z.1 x = if (code b).leaf (paidWord H) then some (paidWord H) else none

def view (b : Bool) : W.Presentation f b where
  Agent := P.A
  Expert := P.E
  X := P.X b
  matrix_eq := P.matrix b
  stage_eq := P.stage b
  noise_eq := P.noise b
  private_bit := P.bit b
  reliable := P.reliable b
  C := P.C b
  integrable := P.integrable b
  actual := P.actual b

def linearView (Q : P.Linear) (b : Bool) : W.LinearPresentation f b where
  toPresentation := P.view b
  index := Q.index
  finite := Q.finite
  S := Q.S
  legal := by change rowSpace Q.S ≤ rowSpace (P.X b).M; rw [P.matrix b]; exact Q.legal
  label := Q.labels b
  code := Q.code b

end Model

def classes (W : Workflow ι ρ m) : Classes ι where
  ongoing := {f | Nonempty (Model W f)}
  initial := {f | ∃ P : Model W f, P.initial}
  linear := {f | ∃ P : Model W f, Nonempty P.Linear}
  initial_ongoing := by rintro f ⟨P,_⟩; exact ⟨P⟩
  linear_initial := by rintro f ⟨P,⟨Q⟩⟩; exact ⟨P,_,Q.phase false⟩

theorem presented (W : Workflow ι ρ m) : Workflow.Presented.{0,0,0,_,_} W (classes W) where
  ongoing := by rintro f ⟨P⟩; exact ⟨P.view false⟩
  linear := by rintro f ⟨P,⟨Q⟩⟩; exact ⟨P.linearView Q false⟩

end
end PaperMath.Bridge
