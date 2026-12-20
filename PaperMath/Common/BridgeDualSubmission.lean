module

public import PaperMath.Common.BridgePath

/-! B.37. A stopped public history and the private observations reconstruct the target submission before feedback. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace Dual

variable {ι β T A E : Type*} (P : Rules ι β T A E)

variable (a : A) (t : T) (e : E) (u : ℕ → β)
  (j n : ℕ) (H : History β) (o : Reads ι) (x : ι → Bool) (w : Noise ι)
  {b : β} {K : History β} {r : Reads ι}

theorem action_at_end
    (he : (P.actualTrace a t e u j n H o).evaluate x w = some (.chosen b K r)) :
    P.agent a K r = .submit b := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    rw [Rules.actualTrace] at he
    split at he
    · contradiction
    cases h : P.agent a H o with
    | query i =>
      simp only [h] at he
      split at he
      · rw [QueryTree.evaluate] at he
        exact ih _ _ _ he
      · contradiction
    | sendBit c | takeExpertBit =>
      simp only [h] at he
      split at he
      · exact ih _ _ _ he
      · contradiction
    | submit c =>
      simp only [h] at he
      split at he
      · rw [QueryTree.evaluate] at he
        cases he
        exact h
      · split at he
        · exact ih _ _ _ he
        · contradiction
    | abandon | stall => simp [h,QueryTree.evaluate] at he

theorem from_stop (hK : completed K = j)
    (ha : P.expertAbandons t e K = false) (hb : P.agent a K r = .submit b)
    (hs : Path.stop x P a t e u j n H o w = some (K,r)) :
    (P.actualTrace a t e u j n H o).evaluate x w = some (.chosen b K r) := by
  induction n generalizing H o w with
  | zero => contradiction
  | succ n ih =>
    rw [Path.stop] at hs
    rw [Rules.actualTrace]
    split at hs
    · rename_i he
      cases hs
      simp [ha] at he
    rename_i hv
    rw [ite_eq_right hv]
    cases h : P.agent a H o with
    | query i =>
      simp only [h] at hs
      dsimp only
      split at hs
      · rename_i hi
        rw [ite_eq_left hi,QueryTree.evaluate]
        exact ih _ _ _ hs
      · contradiction
    | sendBit c | takeExpertBit =>
      simp only [h] at hs
      dsimp only
      split at hs
      · rename_i hi
        rw [ite_eq_left hi]
        exact ih _ _ _ hs
      · contradiction
    | submit c =>
      simp only [h] at hs
      dsimp only
      split at hs
      · cases hs
        rw [ite_eq_left hK, QueryTree.evaluate]
        rw [h] at hb
        cases hb
        rfl
      · rename_i hn
        simp only [not_or,not_not] at hn
        rw [ite_eq_right hn.1,ite_eq_left hn.2]
        exact ih _ _ _ hs
    | abandon =>
      simp only [h] at hs
      cases hs
      rw [h] at hb
      contradiction
    | stall => simp [h] at hs

end Dual

end
end PaperMath.Bridge
