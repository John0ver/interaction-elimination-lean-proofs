module

public import PaperMath.Common.BridgeBeforeStop
public import PaperMath.Common.BridgePath

/-! B.1. With both expert records active, a free submission is exactly the original first submission with empty paid history. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace Before

variable {ι β T A E : Type*} (P : Rules ι β T A E)

variable (t v d : T) (a : A) (e : E) (u : ℕ → β)
  (x : ι → Bool) (w : Noise ι) (b : β) (r : Reads ι)

theorem free_iff (ht : P.expertAbandons t e [] = false)
    (hv : P.expertAbandons v e [] = false) (hd : P.expertAbandons d e [] = false)
    (n : ℕ) (o : Reads ι) :
    ((first P t v).actualTrace (a,e) () () (fun _ => none) 0 n [] o).evaluate x w =
        some (.chosen (some b) [] r) ↔
      (P.actualTrace a d e u 0 n [] o).evaluate x w = some (.chosen b [] r) := by
  induction n generalizing o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate]
  | succ n ih =>
    rw [Rules.actualTrace, Rules.actualTrace]
    have ha : (first P t v).agent (a,e) [] o = cut (P.agent a [] o) := by
      simp [first,decision,ht,hv]
    simp only [show (first P t v).expertAbandons () () [] = false from rfl,
      hd,Bool.false_eq_true,↓reduceIte,ha,
      show (first P t v).allowed [] = P.allowed [] from rfl]
    cases h : P.agent a [] o with
    | query i =>
      simp only [cut]
      split
      · rw [QueryTree.evaluate, QueryTree.evaluate]
        exact ih _ _
      · simp [QueryTree.evaluate]
    | sendBit c | takeExpertBit =>
      simp only [cut,show completed ([] : History (Option β)) = 0 from rfl,
        ↓reduceIte, QueryTree.evaluate,Option.some.injEq,PrefixTrace.chosen.injEq,
        reduceCtorEq,false_and,false_iff]
      split
      · intro he
        obtain ⟨tail,hπ,_,_⟩ :=
          (P.actualTrace_allOutputs a d e u 0 n _ o
            (by rw [completed_paid]; exact le_rfl)).evaluate x w (.chosen b [] r) he
        simp at hπ
      · simp [QueryTree.evaluate]
    | submit c | abandon | stall => simp [cut,completed,QueryTree.evaluate]

theorem active (n : ℕ) (he : P.finiteTrace a d e u 0 n w x =
    some (.chosen b [] r)) : P.expertAbandons d e [] = false := by
  cases h : P.expertAbandons d e [] with
  | false => rfl
  | true => cases n <;> simp [Rules.finiteTrace,Rules.actualTrace,h,QueryTree.evaluate] at he

theorem original (ht : P.expertAbandons t e [] = false)
    (hv : P.expertAbandons v e [] = false) (hd : P.expertAbandons d e [] = false) :
    reach P t v x ((a,e),w) = some ⟨some b,r⟩ ↔
      ∃ n, P.finiteTrace a d e u 0 n w x = some (.chosen b [] r) := by
  rw [reach_iff]
  exact exists_congr fun n => free_iff P t v d a e u x w b r ht hv hd n []

end Before

end
end PaperMath.Bridge
