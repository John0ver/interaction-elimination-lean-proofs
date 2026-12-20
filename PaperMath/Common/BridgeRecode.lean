module

public import PaperMath.Common.BridgeClasses
public import PaperMath.Common.DesignRecode

/-! Recode a richer linear record to the old one. All observations, messages, abandonment, correctness and the entire stopped ledger have the original law. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory Fees
variable {ι ρ κ A E : Type*}

namespace Recode
open Design

theorem via_stop {β T U : Type*} (x : ι → Bool) (P : Rules ι β T A E) (f : U → T)
    (a : A) (u : U) (e : E) (truth : ℕ → β) (j n : ℕ)
    (H : History β) (o : Reads ι) (w : Noise ι) :
    Path.stop x (via P f) a u e truth j n H o w =
      Path.stop x P a (f u) e truth j n H o w := by
  induction n generalizing H o w with
  | zero => rfl
  | succ n ih =>
    rw [Path.stop,Path.stop]
    simp only [show (via P f).expertAbandons u = P.expertAbandons (f u) from rfl,
      show (via P f).expertBit u = P.expertBit (f u) from rfl,
      show (via P f).agent = P.agent from rfl,show (via P f).parser = P.parser from rfl,
      show (via P f).allowed = P.allowed from rfl,ih]

variable [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (N : Matrix κ ι (ZMod 2))
  (g : (κ → ZMod 2) → (ρ → ZMod 2))

def experiment : Experiment ι κ A E m where
  M := N
  stage := X.stage
  P := via X.P g
  privateA := X.privateA
  privateE := X.privateE
  probA := X.probA
  probE := X.probE
  u := X.u
  p := X.p
  low := X.low
  high := X.high
  measurable := via_measurable X.measurable _
  localQueries := X.localQueries

variable (hg : ∀ x, g (N.mulVec x) = X.M.mulVec x)
include hg

theorem trace_eq (x : ι → ZMod 2) (z : Sample A E ι) (j n : ℕ) :
    (experiment X N g).P.finiteTrace z.1.1 (N.mulVec x) z.1.2 (X.answer x) j n z.2
      (observedBits x) =
    X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) j n z.2 (observedBits x) := by
  simp only [experiment,Rules.finiteTrace,via_trace,hg]

theorem success_eq (x : ι → ZMod 2) (j : ℕ) :
    (experiment X N g).G x j = X.G x j := by
  ext z
  simp only [Experiment.G,Rules.eventualEvent,Set.mem_ofPred_eq,Rules.finiteOutcome,
    experiment,Experiment.answer,via_query,hg]

theorem reliability {δ : ℝ} (hr : X.Reliable δ) :
    (experiment X N g).Reliable δ := by
  intro x
  rw [success_eq X N g hg]
  exact hr x

theorem label {τ : Type*} {S : Matrix τ ι (ZMod 2)} (h : X.LabelBits S) :
    (experiment X N g).LabelBits S := by
  intro x y he e H
  change X.P.expertBit (g (N.mulVec x)) e H = X.P.expertBit (g (N.mulVec y)) e H
  rw [hg,hg]
  exact h x y he e H

variable {X} (C : X.Ledger)

def ledger (hg : ∀ x, g (N.mulVec x) = X.M.mulVec x) : (experiment X N g).Ledger where
  reads := C.reads
  paid := C.paid
  measurable_count := C.measurable_count
  measurable_paid := C.measurable_paid
  records x := by
    filter_upwards [C.records x] with z hz
    intro j hj n H o h
    exact hz j hj n H o ((trace_eq X N g hg x z j n).symm.trans h)

theorem endpoint_iff (x : ι → ZMod 2) (z : Sample A E ι) (H : History (BlockAnswer ι)) :
    endpoint (ledger N g C hg) x z H ↔ endpoint C x z H := by
  simp only [endpoint,experiment,ledger,Experiment.answer,via_stop,hg]

def code {τ : Type*} {S : Matrix τ ι (ZMod 2)}
    (hg : ∀ x, g (N.mulVec x) = X.M.mulVec x) (D : Experiment.InitialEncoding C S) :
    Experiment.InitialEncoding (ledger N g C hg) S where
  emit := D.emit
  decode := D.decode
  leaf := D.leaf
  firstLeaf := D.firstLeaf
  lossless := D.lossless
  normal := D.normal
  success x := by
    rw [success_eq X N g hg]
    exact D.success x
  charged := D.charged

end Recode

end
end PaperMath.Bridge
