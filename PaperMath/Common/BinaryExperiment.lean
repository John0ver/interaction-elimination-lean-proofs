module

public import PaperMath.Common.BinaryTrials

/-! O.1. The deterministic odd-majority experiment for one hidden coordinate has a zero-length message and stops after exactly n observations on every path. -/
@[expose] public section
namespace PaperMath.Design.OneBit
noncomputable section
open scoped Classical
open Bridge Transcript Transcript.Protocol BSC Observation MeasureTheory


abbrev World := Unit → ZMod 2
abbrev Ω := Sample Unit Unit Unit
def guess (n : ℕ) (b : Bool) (v : Fin n → Bool) : BlockAnswer Unit :=
  (fun _ => Program.bitCode (majorityBit v),b)

def majority (n : ℕ) (b : Bool) : Lesson Unit (BlockAnswer Unit) World Unit where
  stage _ := 0
  target := 0
  width := 0
  send _ := []
  size _ := rfl
  plan _ _ := samples n (guess n b)
  valid _ _ := valid _ _

variable {p : ℝ} (hp : 1/8 ≤ p ∧ p ≤ 3/8) (n : ℕ) (b : Bool)

def experiment (hp : 1/8 ≤ p ∧ p ≤ 3/8) (n : ℕ) (b : Bool) :
    Experiment Unit Unit Unit Unit 1 where
  M := 0
  stage _ := 0
  P := (majority n b).rules
  privateA := Measure.dirac ()
  privateE := Measure.dirac ()
  probA := inferInstance
  probE := inferInstance
  u := b
  p _ := p
  low _ := hp.1
  high _ := hp.2
  measurable := (majority n b).measurable
  localQueries := (majority n b).local_queries

abbrev result (x : World) := (majority n b).outcome ((experiment hp n b).M.mulVec x)
    ((experiment hp n b).answer x) (observedBits x)

theorem size (x : World) (z : Ω) : (result hp n b x z).1.length = n := by
  unfold result Lesson.outcome
  change ((samples n (guess n b)).run _ _ 0 [] z.2).1.length = n
  rw [length,List.length_nil,zero_add]

def ledger : (experiment hp n b).Ledger where
  reads x z := (result hp n b x z).1
  paid _ _ := 0
  measurable_count x i :=
    measurable_run (observedBits x)
      (fun a => ((majority n b).plan a ((majority n b).send
        ((experiment hp n b).M.mulVec x))).track ((experiment hp n b).answer x) 0 [])
      (fun v => countAt i (v.getD ([],false)).1)
  measurable_paid _ := measurable_const
  records x := Filter.Eventually.of_forall fun z j hj _ _ _ he => by
    have h := (majority n b).records z.1.1 ((experiment hp n b).M.mulVec x)
      (j := j) hj (truth := (experiment hp n b).answer x) (x := observedBits x) (w := z.2) he
    exact ⟨h.1,fun hlast => ⟨(h.2.2 hlast).1,h.2.1⟩⟩

theorem observed (x : World) (z : Ω) : (ledger hp n b).queries x z () = n := by
  have h := Strategy.total_calls (result hp n b x z).1
  rw [Fintype.sum_unique] at h
  exact h.trans (size hp n b x z)

theorem stopped (x : World) (z : Ω) :
    ∃ H, endpoint (ledger hp n b) x z H ∧ Bridge.paidWord H = [] := by
  let X := experiment hp n b
  obtain ⟨j,hj,k,v,H,he,hw,_,ht⟩ :=
    (majority n b).stops (X.M.mulVec x) (X.answer x) (observedBits x) z
  refine ⟨H,⟨?_,k,?_⟩,hw⟩
  · rw [← Bridge.paidWord_length,hw]
    rfl
  · exact Path.stops_of_submission (observedBits x) X.P z.1.1 (X.M.mulVec x)
      () (X.answer x) _ _ k [] [] z.2 he hj (Nat.zero_le _) ht

end
end PaperMath.Design.OneBit
