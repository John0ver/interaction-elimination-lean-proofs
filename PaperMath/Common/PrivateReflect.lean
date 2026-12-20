module

public import PaperMath.Common.PrivateBack

/-! A finite successful replay reflects a finite successful trace with identical responses in the original process. The two histories may differ by paid symbols. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι β A E T Z : Type*}

variable (x : ι → Bool) (P : Rules ι β T A E) (t : T) (z : A × E) (slot : ι → ℕ)
  (u : ℕ → β)

theorem reflect (j n : ℕ) (V H : History β) (o : Reads ι) (w : Noise ι)
    (hc : completed V = completed H) (hj : completed H ≤ j)
    (hl : Back (localRule P t) z H o) {b : β} {K : History β} {r : Reads ι}
    (he : ((rules P t slot).actualTrace z t () u j n V o).evaluate x w =
      some (.chosen b K r)) :
    ∃ k L, (Solo.run (localRule P t) z u j k H o).evaluate x w =
      some (.chosen b L r) := by
  induction n generalizing H V o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    have eq : (rules P t slot).agent z V o =
        outward (choice (localRule P t) z (completed H) o) := by rw [← hc]; rfl
    rw [Rules.actualTrace] at he
    simp only [not_abandoned,Bool.false_eq_true,ite_false,eq] at he
    cases hd : choice (localRule P t) z (completed H) o with
    | none => simp [hd,outward,QueryTree.evaluate] at he
    | some d =>
      obtain ⟨l,hl'⟩ := hl.next hd
      obtain ⟨U,hU,hs,ha,prepend⟩ := reveal hl x u j w b r hl'
      cases d with
      | inl i =>
        change localRule P t z U o = .ask i at ha
        simp only [hd,outward] at he
        split at he
        · simp only [QueryTree.evaluate] at he
          obtain ⟨k,L,hk⟩ := ih V U _ _ (hc.trans hU.symm) (hU.le.trans hj) (hs.read ha _) he
          obtain ⟨l,hl'⟩ := prepend (k+1) L (by simpa only [Solo.run,ha,QueryTree.evaluate] using hk)
          exact ⟨l,L,hl'⟩
        · contradiction
      | inr y =>
        change localRule P t z U o = .submit y at ha
        simp only [hd,outward,hc] at he
        by_cases hj' : completed H = j
        · rw [ite_eq_left hj',QueryTree.evaluate] at he
          injection he with he'
          injection he' with h1 _ h3
          subst b
          subst r
          obtain ⟨l,hl'⟩ := prepend 1 U (by simp [Solo.run,ha,hU,hj',QueryTree.evaluate])
          exact ⟨l,U,hl'⟩
        rw [ite_eq_right hj'] at he
        split at he
        · rename_i hv
          obtain ⟨k,L,hk⟩ := ih (V ++ [.submitted y]) (U ++ [.submitted y]) o w
            (by rw [completed_submitted,completed_submitted,hU,hc])
            (by rw [completed_submitted,hU]; omega) (hs.block ha) he
          obtain ⟨l,hl'⟩ := prepend (k+1) L (by
            rw [Solo.run]
            simp only [ha,hU,hj',ite_false,hv,ite_true]
            simpa only [hv] using hk)
          exact ⟨l,L,hl'⟩
        · contradiction

end
end PaperMath.Bridge.Private
