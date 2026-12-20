module

public import PaperMath.Common.BridgeClasses
public import PaperMath.Common.ZeroRecordSimulation

/-! The actual stopping event determines a consistent ledger at every successful prefix, including on a path that later abandons. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι β A E T Z : Type*}

open PaperMath.Bridge.Path
variable (x : ι → Bool) (P : Rules ι β T A E) (a : A) (t : T) (e : E) (u : ℕ → β)
  (last : ℕ) {K : History β} {r : Reads ι}

theorem extends_reads (n : ℕ) (H : History β) (o : Reads ι) (w : Noise ι)
    (hs : stop x P a t e u last n H o w = some (K,r)) : o <+: r := by
  induction n generalizing H o w with
  | zero => simp [stop] at hs
  | succ n ih =>
    rw [stop] at hs
    split at hs
    · cases hs; exact List.prefix_refl _
    cases ha : P.agent a H o with
    | query i =>
      simp only [ha] at hs
      split at hs
      · exact (List.prefix_append _ _).trans (ih _ _ _ hs)
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [ha] at hs
      split at hs
      · exact ih _ _ _ hs
      · contradiction
    | submit b =>
      simp only [ha] at hs
      split at hs
      · cases hs; exact List.prefix_refl _
      · exact ih _ _ _ hs
    | abandon => simp only [ha] at hs; cases hs; exact List.prefix_refl _
    | stall => simp [ha] at hs

theorem path_record (n : ℕ) (H : History β) (o : Reads ι) (w : Noise ι)
    (hs : stop x P a t e u last n H o w = some (K,r))
    (j : ℕ) (hj : j ≤ last) (hc : completed H ≤ j)
    (k : ℕ) (L : History β) (v : Reads ι)
    (he : (P.actualTrace a t e u j k H o).evaluate x w = some (.chosen (u j) L v)) :
    v <+: r ∧ (j = last → v = r ∧ L = K) := by
  induction k generalizing n H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
  | succ k ih =>
    cases n with
    | zero => simp [stop] at hs
    | succ n =>
      rw [Rules.actualTrace] at he
      rw [stop] at hs
      split at he
      · contradiction
      rename_i h
      rw [ite_eq_right h] at hs
      cases ha : P.agent a H o with
      | query i =>
        simp only [ha] at he hs
        split at he
        · rename_i hi
          rw [ite_eq_left hi] at hs
          rw [QueryTree.evaluate] at he
          exact ih _ _ _ _ hs hc he
        · contradiction
      | sendBit b | takeExpertBit =>
        simp only [ha] at he hs
        split at he
        · rename_i hi
          rw [ite_eq_left hi] at hs
          exact ih _ _ _ _ hs (by rwa [completed_paid]) he
        · contradiction
      | submit b =>
        simp only [ha] at he hs
        split at he
        · rename_i heq
          rw [QueryTree.evaluate] at he
          cases he
          by_cases hj' : j = last
          · rw [ite_eq_left (Or.inl (heq.trans hj'))] at hs
            cases hs
            exact ⟨List.prefix_refl _,fun _ => ⟨rfl,rfl⟩⟩
          rw [ite_eq_right (by simp [heq,hj'])] at hs
          exact ⟨extends_reads _ _ _ _ _ _ _ _ _ _ _ hs,fun h' => (hj' h').elim⟩
        · rename_i hne
          split at he
          · rename_i hb
            rw [ite_eq_right (by simp [hb,show completed H ≠ last by omega])] at hs
            exact ih _ _ _ _ hs (by rw [completed_submitted]; omega) he
          · contradiction
      | abandon | stall => simp [ha,QueryTree.evaluate] at he

end
end PaperMath.Bridge.Private
