module

public import PaperMath.Common.BridgeViewAllStops

/-! The tally and paid-stage indicator up to a submission or earlier abandonment agree with those in the terminal record. -/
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

namespace EndView

variable (j : Fin m)

def both (H : Public ι) (o : Reads ι) : ℝ × ℕ :=
  (bitStage H j,tally (X.blockMask j) o)

theorem both_query (H : Public ι) (o : Reads ι) (i : ι) (b : Bool)
    (hi : X.P.allowed H i = true) (hne : completed H ≠ j.val) :
    both X j H (o ++ [(i,b)]) = both X j H o := by
  have h : (X.stage i).val = completed H := X.localQueries H i hi
  simp [both,tally_snoc,blockMask,h,hne]

theorem both_paid (H : Public ι) (o : Reads ι) (a) (b : Bool)
    (hne : completed H ≠ j.val) :
    both X j (H ++ [.paid a b]) o = both X j H o := by
  simp [both,bitStage,paidStages_append,paidStages,Ne.symm hne]

theorem both_submit (H : Public ι) (o : Reads ι) (b : BlockAnswer ι) :
    both X j (H ++ [.submitted b]) o = both X j H o := by
  simp [both,bitStage,paidStages_append,paidStages]

variable (t : A × E) (x : Word ι) (n : ℕ) (H : Public ι) (o : Reads ι)
  (w : Noise ι) {L : Public ι} {u : Reads ι}

/-- No later action can increase a past block's charge or tally. -/
theorem after (hc : j.val < completed H)
    (hs : stopped X t x (m-1) n H o w = some (L,u)) :
    both X j L u = both X j H o := by
  induction n generalizing H o w with
  | zero => contradiction
  | succ n ih =>
    unfold stopped at hs
    rw [Path.stop] at hs
    split at hs
    · cases hs; rfl
    cases ha : X.P.agent t.1 H o with
    | query i =>
      simp only [ha] at hs
      split at hs
      · rename_i hi
        exact (ih _ _ _ hc hs).trans (both_query X j H o i _ hi hc.ne')
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [ha] at hs
      split at hs
      · exact (ih _ _ _ (by rwa [completed_paid]) hs).trans (both_paid X j H o _ _ hc.ne')
      · contradiction
    | submit b =>
      simp only [ha] at hs
      split at hs
      · cases hs; rfl
      · exact (ih _ _ _ (by rw [completed_submitted]; omega) hs).trans (both_submit X j H o b)
    | abandon => simp only [ha] at hs; cases hs; rfl
    | stall => simp [ha] at hs

/-- Stop at the target submission or any earlier absorption. The two
statistics agree with the full endpoint. They vanish if the run ends
strictly earlier. -/
theorem at_stage (hc : completed H ≤ j.val)
    (h0 : completed H < j.val → both X j H o = 0)
    (hs : stopped X t x (m-1) n H o w = some (L,u)) :
    ∃ K r, stopped X t x j.val n H o w = some (K,r) ∧ both X j K r = both X j L u ∧
      (completed K ≠ j.val → both X j K r = 0) := by
  induction n generalizing H o w with
  | zero => contradiction
  | succ n ih =>
    unfold stopped at hs ⊢
    rw [Path.stop] at hs ⊢
    split at hs
    · rename_i h
      rw [ite_eq_left h]
      cases hs
      exact ⟨_,_,rfl,rfl,fun h => h0 (by omega)⟩
    rename_i h
    rw [ite_eq_right h]
    cases ha : X.P.agent t.1 H o with
    | query i =>
      simp only [ha] at hs ⊢
      split at hs
      · rename_i hi
        rw [ite_eq_left hi]
        exact ih _ _ _ hc (fun hu =>
          (both_query X j H o i _ hi hu.ne).trans (h0 hu)) hs
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [ha] at hs ⊢
      split at hs
      · rename_i hi
        rw [ite_eq_left hi]
        apply ih _ _ _ (by rwa [completed_paid]) _ hs
        rw [completed_paid]
        exact fun hu => (both_paid X j H o _ _ hu.ne).trans (h0 hu)
      · contradiction
    | submit b =>
      simp only [ha] at hs ⊢
      split at hs
      · rename_i hd
        rw [ite_eq_left (by rcases hd with hd | hd; exact Or.inl (by omega); exact Or.inr hd)]
        cases hs
        exact ⟨_,_,rfl,rfl,fun h => h0 (by omega)⟩
      · rename_i hd
        by_cases he : completed H = j.val
        · rw [ite_eq_left (Or.inl he)]
          have ha' := after X j t x n _ _ _ (by rw [completed_submitted]; omega) hs
          exact ⟨_,_,rfl,(ha'.trans (both_submit X j H o b)).symm,fun hn => (hn he).elim⟩
        · rw [ite_eq_right (by tauto)]
          apply ih _ _ _ (by rw [completed_submitted]; omega) _ hs
          intro _
          exact (both_submit X j H o b).trans (h0 (by omega))
    | abandon =>
      simp only [ha] at hs ⊢
      cases hs
      exact ⟨_,_,rfl,rfl,fun h => h0 (by omega)⟩
    | stall => simp [ha] at hs

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
