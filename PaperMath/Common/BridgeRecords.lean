module

public import PaperMath.Common.BridgeReady

/-! Prefix and final observation charges agree with the actual public protocol. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation
variable {ι β T A : Type*}

namespace Lesson

variable {D : Lesson ι β T A} {a : A} {t : T} {H : History β} {r : Reads ι}
  {q : Script ι β} {truth : ℕ → β} {j n : ℕ} {w : Noise ι} {x : ι → Bool}

theorem question {i : ι} {k : Bool → Script ι β} (h : D.Ready a t H r (.ask i k))
    (truth : ℕ → β) (j n : ℕ) (x : ι → Bool) (w : Noise ι) :
    (D.rules.actualTrace a t () truth j (n+1) H r).evaluate x w =
    (D.rules.actualTrace a t () truth j n H
      (r ++ [(i,Bool.xor (x i) (w 0 i))])).evaluate x (fun k => w (k+1)) := by
  have ha : D.rules.allowed H i = true := decide_eq_true h.valid.1
  rw [Rules.actualTrace, h.action, Script.scan]
  simp only [show D.rules.expertAbandons t () H = false from rfl, Bool.false_eq_true,
    ite_false,ha,ite_true,QueryTree.evaluate]

theorem submission {b : β} (ha : D.rules.agent a H r = .submit b)
    (truth : ℕ → β) (j n : ℕ) (x : ι → Bool) (w : Noise ι) :
    (D.rules.actualTrace a t () truth j (n+1) H r).evaluate x w =
    if completed H = j then some (.chosen b H r) else
      if b = truth (completed H) then
        (D.rules.actualTrace a t () truth j n (H ++ [.submitted b]) r).evaluate x w
      else none := by
  rw [Rules.actualTrace, ha]
  simp only [show D.rules.expertAbandons t () H = false from rfl, Bool.false_eq_true, ite_false]
  split_ifs <;> rfl

theorem records_at (h : D.Ready a t H r q) (hj : j ≤ D.target) (hc : completed H ≤ j)
    {v : β} {H' : History β} {obs : Reads ι}
    (he : (D.rules.actualTrace a t () truth j n H r).evaluate x w = some (.chosen v H' obs)) :
    obs <+: (q.run truth x (completed H) r w).1 ∧ paidLength H' = D.width ∧
    (j = D.target → obs = (q.run truth x (completed H) r w).1 ∧
      ((q.run truth x (completed H) r w).2 = true ↔ v = truth j)) := by
  induction q generalizing n H r w with
  | last b =>
    have ht : completed H = D.target := h.valid
    have hj' : completed H = j := by omega
    cases n with
    | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
    | succ n =>
      rw [submission (b := b) h.action,ite_eq_left hj'] at he
      cases he
      exact ⟨List.prefix_refl _,by rw [← paidWord_length,h.word,D.size],
        fun _ => ⟨rfl, by simp [Script.run,Script.track,QueryTree.evaluate,hj']⟩⟩
  | step b q ih =>
    cases n with
    | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
    | succ n =>
      rw [submission (b := b) h.action] at he
      split at he
      · rename_i hstop
        have ht : completed H < D.target := h.valid.1
        cases he
        exact ⟨Script.earlier _ _ _ _ _ _,by rw [← paidWord_length,h.word,D.size],by omega⟩
      · rename_i hne
        split at he
        · rename_i hb
          have hh := ih h.more (by rw [completed_submitted]; omega) he
          simpa only [Script.run,Script.track,ite_eq_left hb,completed_submitted] using hh
        · contradiction
  | ask i k ih =>
    cases n with
    | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
    | succ n =>
      rw [question h] at he
      exact ih _ (h.observe _) hc he

theorem records (D : Lesson ι β T A) (a : A) (t : T) (hj : j ≤ D.target)
    {v : β} {H' : History β} {obs : Reads ι}
    (he : D.rules.finiteTrace a t () truth j n w x = some (.chosen v H' obs)) :
    let out := (D.plan a (D.send t)).run truth x 0 [] w
    obs <+: out.1 ∧ paidLength H' = D.width ∧
    (j = D.target → obs = out.1 ∧ (out.2 = true ↔ v = truth j)) := by
  have hz := D.rules.chosen_stable a t () truth j n (D.width+n) (by omega) [] []
    w x v H' obs he
  rw [D.delivered] at hz
  simpa only [completed_wire] using
    records_at (D.ready_wire a t) hj (by rw [completed_wire]; omega) hz

end Lesson

end
end PaperMath.Bridge
