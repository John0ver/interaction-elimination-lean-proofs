module

public import PaperMath.Common.BridgeSinglePair
public import PaperMath.Common.BridgeSingleLocal

/-! H.14. The error and query count at a fixed opening are the averages of their two conditional values. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy 


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (v : Point A E ι m) (x : Word ι)

abbrev q := state X v.1 v.2.1 v.2.2

abbrev prob (k : ℕ) := fresh X v.1.1 x v.2.1.val k (q X v).1 (q X v).2
  (correct (X.answer x v.2.1.val))

abbrev countMean (k : ℕ) := avg X v.1.1 x v.2.1.val k (q X v).1 (q X v).2
  (capped X .queries k v.2.1).g

theorem prob_bounds (k : ℕ) : 0 ≤ prob X v x k ∧ prob X v x k ≤ 1 :=
  fresh_bounds X _ _ _ _ _ _ _ ((hit X v.2.1 x).bounds)

theorem prob_inc : Monotone (prob X v x) :=
  increasing X _ _ _ _ _ _ (fun r => ((hit X v.2.1 x).bounds r).1)
    (hit X v.2.1 x).pending

theorem count_nn (k : ℕ) : 0 ≤ countMean X v x k :=
  (avg_bounds X _ _ _ _ _ _ _ (capped X .queries k v.2.1).bounds).1

theorem count_inc : Monotone (countMean X v x) := by
  intro k l h
  apply le_trans (avg_mono X v.1.1 x v.2.1.val (capped X .queries k v.2.1) _ _ h)
  apply mean_mono X.nonnegative X.le_one
  intro r
  cases r with
  | none => exact le_rfl
  | some u =>
    simp only [EndView.test]
    split
    · exact capped_mono X .queries v.2.1 h u
    · exact le_rfl

variable (i : ι) (hM : X.M = 0) (hs : Function.Bijective X.stage)
  (hi : X.stage i = v.2.1)
include hM hs hi

theorem prob_pair (k : ℕ) :
    effect X (hit X) k v = (prob X v x k + prob X v (changeBit i x) k) / 2 := by
  refine pair_mean X v i hM hi (fun y => prob X v y k) ?_ x
  intro y z he
  unfold prob
  rw [local_answer X v.2.1 i hs hi y z he]
  exact (local_law X v.1.1 v.2.1 i hM hs hi y z he _ (fun _ => 0) k _ _
    (state_completed X v.1 v.2.1 v.2.2)).1

theorem count_pair (k : ℕ) :
    level X .queries k v =
      (countMean X v x k + countMean X v (changeBit i x) k) / 2 := by
  refine pair_mean X v i hM hi (fun y => countMean X v y k) ?_ x
  intro y z he
  exact (local_law X v.1.1 v.2.1 i hM hs hi y z he (fun _ => 0) _ k _ _
    (state_completed X v.1 v.2.1 v.2.2)).2
end Single

end
end PaperMath.Bridge
