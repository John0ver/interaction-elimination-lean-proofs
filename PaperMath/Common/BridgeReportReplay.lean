module

public import PaperMath.Common.BridgeReportChronology

/-! All true submissions can be recovered from the actual chronological word and the agent tape on success. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (t : A × E) (x : Word ι)

theorem replay_log (j n : ℕ) (H : Public ι) (o : Reads ι) (w : Noise ι)
    (L : Public ι) (u : Reads ι) (hc : completed H ≤ j)
    (he : (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) j n H o).evaluate
      (observedBits x) w = some (.chosen (X.answer x j) L u)) :
    ∀ l ≥ n, ∀ k, completed H ≤ k → k ≤ j →
      X.P.replay t.1 k l H o (logWord X t x j n H o w) = some (X.answer x k) := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    rw [Rules.actualTrace] at he
    split at he
    · contradiction
    rename_i hab
    rintro (_|l) hl k hk hkj
    · omega
    cases ha : X.P.agent t.1 H o with
    | query i =>
      simp only [ha] at he
      split at he
      · rename_i hi
        rw [QueryTree.evaluate] at he
        simp only [logWord,hab,Bool.false_eq_true,ha,hi,↓reduceIte,Rules.replay]
        exact ih _ _ _ hc he l (by omega) k hk hkj
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [ha] at he
      split at he
      · rename_i hi
        simp only [logWord,hab,Bool.false_eq_true,ha,hi,↓reduceIte,Rules.replay,List.tail_cons]
        exact ih _ _ _ (by rwa [completed_paid]) he l (by omega) k (by rwa [completed_paid]) hkj
      · contradiction
    | submit b =>
      simp only [ha] at he
      split at he
      · rename_i h
        rw [QueryTree.evaluate] at he
        have heq : b = X.answer x j := (PrefixTrace.chosen.inj (Option.some.inj he)).1
        have hkj' : k = j := by omega
        simp [Rules.replay,ha,h,hkj',heq]
      · rename_i hne
        split at he
        · rename_i hv
          simp only [logWord,hab,Bool.false_eq_true,ha,hne,hv,ne_eq,not_true_eq_false,false_or,↓reduceIte,Rules.replay]
          by_cases hk' : completed H = k
          · simp [hk']
          · rw [ite_eq_right hk']
            rw [hv] at he
            exact ih _ _ _ (by rw [completed_submitted]; omega) he l (by omega) k
              (by rw [completed_submitted]; omega) hkj
        · contradiction
    | abandon | stall => simp [ha,QueryTree.evaluate] at he

end Report

end
end PaperMath.Bridge
