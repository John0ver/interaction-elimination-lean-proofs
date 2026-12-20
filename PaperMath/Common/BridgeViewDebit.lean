module

public import PaperMath.Common.BridgeViewCharges
public import PaperMath.Common.BridgeViewShape

/-! Charge each successful continuation to a marked stage or to the corresponding observations in the actual ledger. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

def debit : Payoff ι m := fun j x H r =>
  correct (X.answer x j.val) r - free (X.answer x j.val) H r

def work : Payoff ι m := fun j x H =>
  used (X.blockMask j) (X.answer x j.val) H

theorem debit_nn (j : Fin m) (x : Word ι) (H : Public ι) (r : Result ι) :
    0 ≤ debit X j x H r := by
  cases r with
  | none => simp [debit,correct,free]
  | some r =>
    cases r with
    | pending => simp [debit,correct,free]
    | chosen u K o =>
      simp only [debit,correct,free]
      split_ifs <;> norm_num
      tauto

omit [Fintype ι] in
theorem mean_difference (p : ι → ℝ) (y : ι → Bool) (T : QueryTree ι β)
    (f g : Option β → ℝ) :
    T.mean p y (fun a => f a - g a) = T.mean p y f - T.mean p y g := by
  induction T with
  | terminal r => simp [mean_terminal]
  | query i next ih => simp only [mean_query,ih,mul_sub,Finset.sum_sub_distrib]

variable (t : A × E) (x : Word ι) (k : ℕ) (j : Fin m) (H : Public ι) (o : List (ι × Bool))

theorem debit_run (hc : completed H = j.val) :
    run X t x k (debit X) j (H,o) ≤
      run X t x k (lift (pay X (marked X))) j (H,o) := by
  simp only [run,fresh,mean]
  apply QueryTree.expect_mono X.nonnegative X.le_one
  intro r
  cases he : (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) j.val k H o).answer r with
  | none => simp [debit,correct,free,lift,pay,Test.none]
  | some a =>
    have hs := (trace_shape X t x j j.val k H o hc.le).answer r a he
    cases a with
    | pending => simp [debit,correct,free,lift,pay,Test.pending]
    | chosen v L u =>
      obtain ⟨hp,hl,_⟩ := hs
      by_cases hv : v = X.answer x j.val
      · by_cases hb : j.val ∈ paidStages 0 L
        · simp only [debit,correct,free,hv,lift,pay,marked,earned,bitStage,hb,↓reduceIte]
          split <;> norm_num
        have heq := (opening_of_free L j.val hl hb).2 H hp hc
        subst H
        simp [debit,correct,free,hv,lift,pay,marked,earned,bitStage,hb]
      simp [debit,correct,free,hv,lift,pay,marked,earned]

theorem work_run (hc : completed H = j.val) (ho : tally (X.blockMask j) o = 0) :
    run X t x k (work X) j (H,o) ≤
      run X t x k (lift (pay X (recorded X k))) j (H,o) := by
  simp only [run,fresh,mean]
  apply QueryTree.expect_mono X.nonnegative X.le_one
  intro r
  cases he : (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) j.val k H o).answer r with
  | none => simp [work,used,lift,pay,Test.none]
  | some a =>
    have hs := (trace_shape X t x j j.val k H o hc.le).answer r a he
    cases a with
    | pending => simp [work,used,lift,pay,Test.pending]
    | chosen v L u =>
      have hn : tally (X.blockMask j) u ≤ k := by simpa only [ho,zero_add] using hs.2.2.1
      have hnr : (tally (X.blockMask j) u:ℝ) ≤ k := Nat.cast_le.mpr hn
      simp only [work,used,lift,pay,recorded,earned,min_eq_left hnr]
      split
      · rename_i h
        rw [ite_eq_left h.1]
      · split <;> positivity

end Opening
end ViewTest

end
end PaperMath.Bridge
