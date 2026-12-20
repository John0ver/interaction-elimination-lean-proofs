module

public import PaperMath.Common.StageActions

/-! The pre-stage induction on actual finite prefixes. Earlier response
probabilities agree throughout a group. A paid expert bit partitions that
group into the two disjoint prescribed reply fibers. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open Transcript Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)
  (a : A) (e : E) (j : Fin m) (k : ℕ)

theorem group_bound (v : ι → ZMod 2) (H : Public ι) (o : List (ι × Bool))
    (hH : completed H ≤ j.val) :
    ∑ x ∈ X.peers e j v H, X.difference a e j k H o x ≤ 0 := by
  induction k generalizing H o with
  | zero =>
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]
  | succ k ih =>
    rcases hH.eq_or_lt with he | hlt
    · exact X.group_at_entry a e j (k+1) H o v he
    cases ha : X.P.agent a H o with
    | abandon =>
      exact Finset.sum_nonpos (fun x _ => X.difference_stopped a e j k H o x (.inl ha))
    | stall =>
      exact Finset.sum_nonpos (fun x _ => X.difference_stopped a e j k H o x (.inr (.inl ha)))
    | submit b =>
      have h := ih (H ++ [.submitted b]) o (by rw [completed_submitted]; exact hlt)
      rw [X.peers_submit] at h
      exact (Finset.sum_le_sum fun x _ => X.difference_submit a e j k H o x b ha hlt).trans h
    | sendBit b =>
      have h := ih (H ++ [.paid .agent b]) o (by rw [completed_paid]; exact hlt.le)
      rw [X.peers_agent] at h
      exact (Finset.sum_le_sum fun x _ => X.difference_send a e j k H o x b ha).trans h
    | takeExpertBit =>
      let f := fun x => X.P.expertBit (X.M.mulVec x) e H
      rw [← Finset.sum_fiberwise (X.peers e j v H) f]
      apply Finset.sum_nonpos
      intro b _
      have h := ih (H ++ [.paid .expert b]) o (by rw [completed_paid]; exact hlt.le)
      rw [X.peers_expert] at h
      apply le_trans _ h
      apply Finset.sum_le_sum
      intro x hx
      have he : X.P.expertBit (X.M.mulVec x) e H = b := (Finset.mem_filter.mp hx).2
      exact he ▸ X.difference_receive a e j k H o x ha
    | query i =>
      by_cases hi : X.P.allowed H i = true
      · have hs : (X.stage i).val = completed H := X.localQueries H i hi
        calc
          _ ≤ ∑ x ∈ X.peers e j v H, ∑ b, responseMass (X.p i) (observedBits v i) b *
              X.difference a e j k H (o ++ [(i,b)]) x := by
            apply Finset.sum_le_sum
            intro x hx
            have he := congrFun ((X.mem_peers e j v x H).mp hx).1 i
            simp only [earlier,hs,hlt,ite_true] at he
            rw [← (observedBits_eq_iff x v i).mpr he]
            exact X.difference_query a e j k H o x i ha hi
          _ ≤ 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_nonpos
            intro b _
            rw [← Finset.mul_sum]
            exact mul_nonpos_of_nonneg_of_nonpos
              (responseMass_nonneg (X.nonnegative i) (X.le_one i) _ _) (ih _ _ hlt.le)
      · exact Finset.sum_nonpos fun x _ =>
          X.difference_stopped a e j k H o x (.inr (.inr ⟨i,ha,hi⟩))

theorem fixed_tape_comparison :
    (∑ x, X.weightedFree a e j k [] [] x) ≤ 2 * ∑ x, X.prefixError a e j k [] [] x := by
  have h : ∑ x, X.difference a e j k [] [] x ≤ 0 := by
    rw [← Finset.sum_fiberwise Finset.univ (X.earlier j)]
    apply Finset.sum_nonpos
    intro v _
    rw [← X.peers_start e j v]
    exact X.group_bound a e j k v [] [] (by simp [completed])
  simpa only [difference,Finset.sum_sub_distrib,← Finset.mul_sum,sub_nonpos] using h

end
end PaperMath.Observation.Experiment
