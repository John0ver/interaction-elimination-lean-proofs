module

public import PaperMath.Common.BridgeViewCut

/-! B.49. Coupling of the common prefix with the actual continuation after any fixed private history. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

variable {ι β T A E : Type*} (P : Rules ι β T A E)
  (a : A) (H : History β) (o : Reads ι)

abbrev start : Opening ι β :=
  ⟨P.allowed H,fun r => P.agent a H (o ++ r)⟩

variable (t : T) (e : E) (u : ℕ → β) (j : ℕ)
  (x y : ι → Bool) (w : Stream ι) (v : β) (r : Reads ι)

/-- An observation is appended to the existing private view. The stopped
trace stores only the new portion. Both words agree on the allowed coordinates. -/
theorem unchanged (hj : completed H = j) (ht : P.expertAbandons t e H = false)
    (hx : ∀ i, P.allowed H i = true → x i = y i) (n : ℕ) (l : Reads ι) :
    (((start P a H o).gate (fun _ : Unit => false)).actualTrace () () ()
        (fun _ => none) 0 n [] l).evaluate x w = some (.chosen (some v) [] r) ↔
      (P.actualTrace a t e u j n H (o ++ l)).evaluate y w =
        some (.chosen v H (o ++ r)) := by
  induction n generalizing l w with
  | zero => simp [Rules.actualTrace, QueryTree.evaluate]
  | succ n ih =>
    rw [Rules.actualTrace, Rules.actualTrace]
    simp only [ht,Bool.false_eq_true,↓reduceIte]
    cases h : P.agent a H (o ++ l) with
    | query i =>
      simp only [Before.cut]
      by_cases hi : P.allowed H i = true
      · simp only [hi,↓reduceIte,QueryTree.evaluate,hx i hi,List.append_assoc]
        exact ih _ _
      · simp [hi,QueryTree.evaluate]
    | sendBit c | takeExpertBit =>
      simp only [Before.cut,show completed ([] : History (Option β)) = 0 from rfl,
        ↓reduceIte, QueryTree.evaluate,Option.some.injEq,PrefixTrace.chosen.injEq,
        reduceCtorEq,false_and,false_iff]
      split
      · intro he
        obtain ⟨tail,hπ,_,_⟩ :=
          (P.actualTrace_allOutputs a t e u j n _ (o ++ l)
            (by rw [completed_paid]; exact hj.le)).evaluate y w (.chosen v H (o ++ r)) he
        have hn := congrArg List.length hπ
        simp only [List.length_append,List.length_cons,List.length_nil] at hn
        omega
      · simp [QueryTree.evaluate]
    | submit c | abandon | stall => simp [Before.cut,hj,QueryTree.evaluate,show completed
        ([] : History (Option β)) = 0 from rfl]

theorem free_path (hj : completed H = j) (hx : ∀ i, P.allowed H i = true → x i = y i) :
    P.expertAbandons t e H = false ∧ (start P a H o).trace x w = some ⟨some v,r⟩ ↔
      ∃ n, (P.actualTrace a t e u j n H o).evaluate y w = some (.chosen v H (o ++ r)) := by
  have h (ht : P.expertAbandons t e H = false) :
      (start P a H o).trace x w = some ⟨some v,r⟩ ↔
      ∃ n, (P.actualTrace a t e u j n H o).evaluate y w = some (.chosen v H (o ++ r)) := by
    rw [Opening.trace,Opening.read_iff]
    exact exists_congr fun n => by
      simpa only [Rules.finiteTrace,List.append_nil] using
        unchanged P a H o t e u j x y w v r hj ht hx n []
  constructor
  · exact fun hh => (h hh.1).mp hh.2
  · rintro ⟨n,hn⟩
    have ht : P.expertAbandons t e H = false := by
      cases hb : P.expertAbandons t e H with
      | false => rfl
      | true => cases n <;> simp [Rules.actualTrace,hb,QueryTree.evaluate] at hn
    exact ⟨ht,(h ht).mpr ⟨n,hn⟩⟩

end PairLaw
end ViewTest

end
end PaperMath.Bridge
