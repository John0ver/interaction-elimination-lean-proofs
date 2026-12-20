module

public import PaperMath.Common.BridgeMean
public import PaperMath.Common.BridgeMix
public import PaperMath.Common.BridgeStops

/-! An initial lesson is a record-only word followed by a privately randomized finite policy. One agent tape covers both possible private bits and all messages. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees MeasureTheory
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

structure Strategy (W : Workflow ι ρ m) (M : Type*) where
  width : ℕ
  encode : (ρ → ZMod 2) → M
  write : M → List Bool
  parse : List Bool → M
  size : ∀ t, (write t).length = width
  recover : ∀ t, parse (write t) = t
  act : Bool → M → Mix (Script ι (BlockAnswer ι))
  legal : ∀ b t, (act b t).Every fun q =>
    q.Valid (fun i => (W.stage i).val) (m-1) 0

namespace Strategy
variable [Fintype M] (P : Strategy W M)

abbrev seeds := Mix.table (fun t : Bool × M => P.act t.1 t.2)
abbrev Seed := Fin P.seeds.n

def μA : Measure P.Seed :=
  FiniteProductLaw.atomMeasure P.seeds.mass P.seeds.nonneg P.seeds.total

instance prob : IsProbabilityMeasure P.μA := by unfold μA; infer_instance

def lesson (b : Bool) : Lesson ι (BlockAnswer ι) (ρ → ZMod 2) P.Seed where
  stage i := (W.stage i).val
  target := m-1
  width := P.width
  send t := P.write (P.encode t)
  size _ := P.size _
  plan a w := P.seeds.val a (b,P.parse w)
  valid a t := Mix.table_every (fun t : Bool × M => P.act t.1 t.2)
    (f := fun _ q => q.Valid (fun i => (W.stage i).val) (m-1) 0)
    (fun k => P.legal k.1 k.2) a (b,P.parse (P.write (P.encode t)))

def X (b : Bool) : Experiment ι ρ P.Seed Unit m where
  M := W.M
  stage := W.stage
  P := (P.lesson b).rules
  privateA := P.μA
  privateE := Measure.dirac ()
  probA := inferInstance
  probE := inferInstance
  u := b
  p := W.p
  low i := (W.noise i).1
  high i := (W.noise i).2
  measurable := (P.lesson b).measurable
  localQueries := (P.lesson b).local_queries

abbrev result (b : Bool) (x : ι → ZMod 2) :=
  (P.lesson b).outcome (W.M.mulVec x) ((P.X b).answer x) (observedBits x)

theorem terminal (b : Bool) (x : ι → ZMod 2) (z : Sample P.Seed Unit ι) :
    ∃ j, j ≤ m-1 ∧ ∃ n v K,
      (P.X b).P.finiteTrace z.1.1 (W.M.mulVec x) () ((P.X b).answer x) j n z.2
        (observedBits x) = some (.chosen v K (P.result b x z).1) ∧
      paidWord K = P.write (P.encode (W.M.mulVec x)) ∧ ((P.result b x z).2 = true ↔ v = (P.X b).answer x j) ∧
      (v = (P.X b).answer x j → j = m-1) :=
  (P.lesson b).stops _ _ _ z

theorem event (b : Bool) (x : ι → ZMod 2) (z : Sample P.Seed Unit ι) :
    z ∈ (P.X b).G x (m-1) ↔ (P.result b x z).2 = true :=
  (P.lesson b).correct_iff _ _ _ z

def avg (b : Bool) (x : ι → ZMod 2) (f : Bool → ℕ → ℝ) : ℝ :=
  (P.act b (P.encode (W.M.mulVec x))).avg fun q =>
    q.avg W.p (observedBits x) (blockAnswer W.stage b x) 0 f

end Strategy

end
end PaperMath.Bridge
