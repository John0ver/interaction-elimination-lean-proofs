module

public import PaperMath.Common.SensorClasses

/-! All coordinate protocols can still be used verbatim, with unchanged bills, stopping events, paid labels and private measures. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation Transcript.Protocol Fees LocalParity MeasureTheory
variable {ι ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m} {f : Profile ι}

namespace Primitive

def liftTest {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (X : Observation.Experiment ι ρ A E m) : Sensors.Experiment ι ρ ι A E m where
  M := X.M
  stage := X.stage
  slot := X.stage
  cover i := {i}
  marked i := Finset.singleton_nonempty i
  local_cover _ _ hi := congrArg X.stage (Finset.mem_singleton.mp hi)
  data := observedBits
  reads_only x y i he := (observedBits_eq_iff x y i).mpr (he i (Finset.mem_singleton_self i))
  P := X.P
  privateA := X.privateA
  privateE := X.privateE
  probA := X.probA
  probE := X.probE
  u := X.u
  p := X.p
  low := X.low
  high := X.high
  measurable := X.measurable
  localQueries := X.localQueries

def liftLedger {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {X : Observation.Experiment ι ρ A E m} (C : X.Ledger) : (liftTest X).Ledger where
  reads := C.reads
  paid := C.paid
  measurable_count := C.measurable_count
  measurable_paid := C.measurable_paid
  records := C.records

variable (U : Menu W s) (hs : 1 ≤ s) (P : Bridge.Model W f)

def extend (hs : 1 ≤ s) : Model U f where
  Key := ι
  A := P.A
  E := P.E
  X b := liftTest (P.X b)
  matrix := P.matrix
  stage := P.stage
  supplied k := by
    refine ⟨W.stage k,Tool.singleton hs W.p W.noise k,U.singleton hs k,?_⟩
    intro b
    refine ⟨congrFun (P.stage b) k,congrFun (P.noise b) k,?_⟩
    intro x
    rw [Tool.singleton_answer]
    exact (show ∀ z : ZMod 2, decide (z ≠ 0) = LocalParity.read z by decide) (x k)
  arity b k := by change ({k} : Finset ι).card ≤ s; simpa using hs
  bit := P.bit
  parser := P.parser
  allowed := P.allowed
  expert := P.expert
  abandonment := P.abandonment
  tapeA := P.tapeA
  tapeE := P.tapeE
  reliable := P.reliable
  C b := liftLedger (P.C b)
  ends := P.ends
  integrable := P.integrable
  actual := P.actual

def code (D : P.Linear) (b : Bool) :
    Sensors.Experiment.InitialEncoding (liftLedger (P.C b)) D.S where
  emit := (D.code b).emit
  decode := (D.code b).decode
  leaf := (D.code b).leaf
  firstLeaf := (D.code b).firstLeaf
  lossless := (D.code b).lossless
  normal := (D.code b).normal
  success := (D.code b).success
  charged := (D.code b).charged

def extendLinear (D : P.Linear) : (extend U P hs).Linear where
  index := D.index
  finite := D.finite
  S := D.S
  legal := D.legal
  labels := D.labels
  code := code P D
  phase := D.phase
  emitted := D.emitted

include hs in
theorem initial : (Bridge.classes W).initial ⊆ (classes U).initial := by
  rintro g ⟨R,h⟩
  exact ⟨extend U R hs,h⟩

include hs in
theorem linear : (Bridge.classes W).linear ⊆ (classes U).linear := by
  rintro g ⟨R,⟨D⟩⟩
  exact ⟨extend U R hs,⟨extendLinear U hs R D⟩⟩

end Primitive

end
end PaperMath.Sensors
