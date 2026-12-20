module

public import PaperMath.Common.BridgeDualRules

/-! B.37. The joint stopping rule terminates no later than either actual terminating run, with a common response stream. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace Dual

variable {ι β T A E : Type*} (P : Rules ι β T A E)

variable (t v : T) (e : E) (a : A) (d : T) (u : ℕ → β)
  (x : ι → Bool) (w : Noise ι) (j last n : ℕ) (H : History β) (o : Reads ι)
  {K : History β} {r : Reads ι}

theorem termination (hd : d = t ∨ d = v) (hj : j ≤ last) (hH : completed H ≤ j)
    (hs : Path.stop x P a d e u last n H o w = some (K,r)) :
    ∃ L, Path.stop x (pair P t v e) a d e u j n H o w = some L := by
  induction n generalizing H o w with
  | zero => contradiction
  | succ n ih =>
    rw [Path.stop] at hs ⊢
    split
    · exact ⟨_,rfl⟩
    rename_i h
    have ha : P.expertAbandons d e H ≠ true := by
      simp [pair] at h
      rcases hd with rfl|rfl <;> simp [h]
    rw [ite_eq_right ha] at hs
    simp only [show (pair P t v e).agent a H o = check P t v e H (P.agent a H o) from rfl,
      show (pair P t v e).allowed = P.allowed from rfl,
      show (pair P t v e).parser = P.parser from rfl,
      show (pair P t v e).expertBit d e = P.expertBit t e from rfl]
    cases hp : P.agent a H o with
    | query i =>
      simp only [hp] at hs
      simp only [check]
      split at hs
      · rename_i hi
        rw [ite_eq_left hi]
        exact ih _ _ _ hH hs
      · contradiction
    | sendBit b =>
      simp only [hp] at hs
      simp only [check]
      split at hs
      · rename_i hi
        rw [ite_eq_left hi]
        exact ih _ _ _ (by rwa [completed_paid]) hs
      · contradiction
    | takeExpertBit =>
      simp only [hp] at hs
      by_cases hb : P.expertBit t e H = P.expertBit v e H
      · have ht : P.expertBit t e H = P.expertBit d e H := by
          rcases hd with rfl|rfl <;> trivial
        simp only [check,ite_eq_left hb]
        split at hs
        · rename_i hi
          rw [ite_eq_left hi,ht]
          exact ih _ _ _ (by rwa [completed_paid]) hs
        · contradiction
      · simp [check,hb]
    | submit b =>
      simp only [hp] at hs
      simp only [check]
      split
      · exact ⟨_,rfl⟩
      rename_i hh
      simp only [not_or,not_not] at hh
      rw [ite_eq_right (by simp [hh.2,show completed H ≠ last by omega])] at hs
      exact ih _ _ _ (by rw [completed_submitted]; omega) hs
    | abandon => simp [check]
    | stall => simp [hp] at hs

end Dual

end
end PaperMath.Bridge
