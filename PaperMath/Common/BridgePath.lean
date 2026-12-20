module

public import PaperMath.Common.BridgeScript

/-! Termination in the original protocol, including private abandonment. The stopping record is taken just before the last reached submission or at abandonment. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation
variable {ι β T A E : Type*}

namespace Path

def stop (x : ι → Bool) (P : Rules ι β T A E) (a : A) (t : T) (e : E) (truth : ℕ → β) (lastStage : ℕ) :
    ℕ → History β → Reads ι → Noise ι → Option (History β × Reads ι)
  | 0, _, _, _ => none
  | n+1, H, r, w =>
    if P.expertAbandons t e H then some (H,r) else
    match P.agent a H r with
    | .query i => if P.allowed H i then
        stop x P a t e truth lastStage n H (r ++ [(i,Bool.xor (x i) (w 0 i))]) (fun l => w (l+1))
      else none
    | .sendBit b => if P.parser H = .agent then
        stop x P a t e truth lastStage n (H ++ [.paid .agent b]) r w else none
    | .takeExpertBit => if P.parser H = .expert then
        stop x P a t e truth lastStage n (H ++ [.paid .expert (P.expertBit t e H)]) r w else none
    | .submit b => if completed H = lastStage ∨ b ≠ truth (completed H) then some (H,r)
        else stop x P a t e truth lastStage n (H ++ [.submitted b]) r w
    | .abandon => some (H,r)
    | .stall => none

theorem stops_of_submission (x : ι → Bool) (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (lastStage j n : ℕ) (H : History β) (r : Reads ι) (w : Noise ι)
    {b : β} {K : History β} {v : Reads ι}
    (he : (P.actualTrace a t e truth j n H r).evaluate x w = some (.chosen b K v))
    (hj : j ≤ lastStage) (hc : completed H ≤ j) (ht : b = truth j → j = lastStage) :
    stop x P a t e truth lastStage n H r w = some (K,v) := by
  induction n generalizing H r w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    rw [Rules.actualTrace] at he
    rw [stop]
    split at he
    · contradiction
    rename_i h
    rw [ite_eq_right h]
    cases ha : P.agent a H r with
    | query i =>
      simp only [ha] at he ⊢
      split at he
      · rename_i hi
        rw [ite_eq_left hi]
        rw [QueryTree.evaluate] at he
        exact ih _ _ _ he hc
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [ha] at he ⊢
      split at he
      · rename_i hi
        rw [ite_eq_left hi]
        exact ih _ _ _ he (by rwa [completed_paid])
      · contradiction
    | submit c =>
      simp only [ha] at he ⊢
      split at he
      · rename_i hj'
        rw [QueryTree.evaluate] at he
        cases he
        rw [ite_eq_left]
        by_cases hh : b = truth j
        · exact Or.inl (hj'.trans (ht hh))
        · exact Or.inr (by rwa [hj'])
      · rename_i hne
        split at he
        · rename_i heq
          rw [ite_eq_right (by simp [heq,show completed H ≠ lastStage by omega])]
          exact ih _ _ _ he (by rw [completed_submitted]; omega)
        · contradiction
    | abandon | stall => simp [ha,QueryTree.evaluate] at he

theorem stable (x : ι → Bool) (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (lastStage n k : ℕ) (H : History β) (r : Reads ι) (w : Noise ι)
    {v : History β × Reads ι} (he : stop x P a t e truth lastStage n H r w = some v)
    (hk : n ≤ k) : stop x P a t e truth lastStage k H r w = some v := by
  induction n generalizing k H r w with
  | zero => simp [stop] at he
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hk' := Nat.le_of_succ_le_succ hk
      rw [stop] at he ⊢
      split
      · rename_i h
        rwa [ite_eq_left h] at he
      · rename_i h
        rw [ite_eq_right h] at he
        cases ha : P.agent a H r <;> simp only [ha] at he ⊢
        all_goals first | exact he | split
        all_goals
          rename_i h'
          first
          | rw [ite_eq_left h'] at he
          | rw [ite_eq_right h'] at he
        all_goals first | exact he | exact ih _ _ _ _ he hk'

end Path

end
end PaperMath.Bridge
