module

public import PaperMath.Common.BridgePath
public import PaperMath.Common.ObservationCase

/-! B.8. After a successful stage, later failed submissions and abandonment leave every count of that block unchanged. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace Residual

variable {ι β T A E : Type*} (P : Rules ι β T A E)

variable (a : A) (t : T) (e : E) (u : ℕ → β) (x : ι → Bool)
  (last j : ℕ) (D : ι → Bool) (hD : P.EndsAt j D)
  (n : ℕ) (H : History β) (r : Reads ι) (w : Noise ι)
  {K : History β} {l : Reads ι}

include hD in
theorem no_more (hH : j < completed H)
    (hs : Path.stop x P a t e u last n H r w = some (K,l)) : tally D l = tally D r := by
  induction n generalizing H r w with
  | zero => contradiction
  | succ n ih =>
    rw [Path.stop] at hs
    split at hs
    · cases hs; rfl
    cases ha : P.agent a H r with
    | query i =>
      simp only [ha] at hs
      split at hs
      · rename_i hi
        rw [ih _ _ _ hH hs,tally_snoc,hD H i hH hi]
        simp
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [ha] at hs
      split at hs
      · exact ih _ _ _ (by rwa [completed_paid]) hs
      · contradiction
    | submit b =>
      simp only [ha] at hs
      split at hs
      · cases hs; rfl
      · exact ih _ _ _ (by rw [completed_submitted]; omega) hs
    | abandon => simp only [ha] at hs; cases hs; rfl
    | stall => simp [ha] at hs

include hD in
theorem stage_count (hj : j ≤ last) (hH : completed H ≤ j)
    {H' : History β} {l' : Reads ι}
    (he : (P.actualTrace a t e u j n H r).evaluate x w = some (.chosen (u j) H' l'))
    (hs : Path.stop x P a t e u last n H r w = some (K,l)) :
    tally D l = tally D l' := by
  induction n generalizing H r w with
  | zero => contradiction
  | succ n ih =>
    rw [Rules.actualTrace] at he
    rw [Path.stop] at hs
    split at he
    · contradiction
    rename_i ha
    rw [ite_eq_right ha] at hs
    cases hv : P.agent a H r with
    | query i =>
      simp only [hv] at he hs
      split at he
      · rename_i hi
        rw [ite_eq_left hi] at hs
        rw [QueryTree.evaluate] at he
        exact ih _ _ _ hH he hs
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [hv] at he hs
      split at he
      · rename_i hi
        rw [ite_eq_left hi] at hs
        exact ih _ _ _ (by rwa [completed_paid]) he hs
      · contradiction
    | submit b =>
      simp only [hv] at he hs
      split at he
      · rename_i hj'
        rw [QueryTree.evaluate] at he
        cases he
        split at hs
        · cases hs; rfl
        · exact no_more P a t e u x last j D hD n _ _ _
            (by rw [completed_submitted]; omega) hs
      · rename_i hj'
        split at he
        · rename_i hb
          rw [ite_eq_right (by simp [hb,show completed H ≠ last by omega])] at hs
          exact ih _ _ _ (by rw [completed_submitted]; omega) he hs
        · contradiction
    | abandon | stall => simp [hv,QueryTree.evaluate] at he

end Residual

end
end PaperMath.Bridge
