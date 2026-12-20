module

public import PaperMath.Common.UninformedTransfer

/-! The same answer on the flipped input fails for the first time
at the target. All earlier submissions actually succeeded. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Transcript Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

def alternate (x y : ι → ZMod 2) (k : ℕ) :=
  X.P.eventualEvent (X.M.mulVec x) (X.answer x) k (observedBits y)
    (some (.chosen (X.answer x k)))

theorem outcome_eq (x y : ι → ZMod 2) (he : X.M.mulVec x = X.M.mulVec y)
    (k : ℕ) (hp : ∀ j, j < k → X.answer x j = X.answer y j)
    (z : Sample A E ι) (n : ℕ) :
    X.P.finiteOutcome z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) k n z.2 (observedBits y) =
    X.P.finiteOutcome z.1.1 (X.M.mulVec y) z.1.2 (X.answer y) k n z.2 (observedBits y) := by
  rw [he,← X.P.finiteTrace_erase,← X.P.finiteTrace_erase]
  unfold Rules.finiteTrace
  rw [X.P.before_feedback _ _ _ _ (X.answer y) _ _ _ _ (Nat.zero_le _) hp]

theorem first_wrong (x y : ι → ZMod 2) (j : Fin m) (he : X.M.mulVec x = X.M.mulVec y)
    (hp : ∀ k, k < j.val → X.answer x k = X.answer y k)
    (hd : X.answer x j.val ≠ X.answer y j.val) :
    X.alternate x y j.val ⊆ X.firstFailure y j := by
  intro z hz
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨n,hn⟩ := hz
    rw [X.outcome_eq x y he j.val hp z n] at hn
    have h1 := X.P.finiteOutcome_stable z.1.1 (X.M.mulVec y) z.1.2 (X.answer y) j.val z.2
      (observedBits y) (le_max_left n k) (by rw [hn]; simp)
    have h2 := X.P.finiteOutcome_stable z.1.1 (X.M.mulVec y) z.1.2 (X.answer y) j.val z.2
      (observedBits y) (le_max_right n k) (by rw [hk]; simp)
    rw [hn] at h1
    rw [hk] at h2
    exact hd (PrefixAnswer.chosen.inj (Option.some.inj (h1.symm.trans h2)))
  · refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_
    obtain ⟨n,hn⟩ := X.P.success_subset_earlier _ _ _ _ (show i.val ≤ j.val from hi.le)
      (observedBits y) hz
    rw [X.outcome_eq x y he i.val (fun k hk => hp k (hk.trans hi)) z n,hp i.val hi] at hn
    exact ⟨n,hn⟩

def changeBit (i : ι) : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
  Equiv.addRight (Pi.single i 1)

omit [Fintype ι] in
theorem change_other (x : ι → ZMod 2) (i k : ι) (hne : k ≠ i) :
    x k = changeBit i x k := by simp [changeBit,Pi.single_eq_of_ne hne]

omit [Fintype ι] in
theorem change_self (x : ι → ZMod 2) (i : ι) : x i ≠ changeBit i x i := by
  simp [changeBit]

theorem alternate_failure (hM : X.M = 0) (x : ι → ZMod 2) (i : ι) :
    X.alternate x (changeBit i x) (X.stage i).val ⊆
      X.firstFailure (changeBit i x) (X.stage i) := by
  apply X.first_wrong
  · simp [hM]
  · exact earlier_answers X.stage X.u _ _ _ fun k hk =>
      change_other x i k (fun e => (by rw [e] at hk; exact (lt_irrefl _ hk)))
  · intro e
    exact change_self x i ((blockAnswer_eq_iff X.stage X.u _ _ _).mp e i rfl)

end
end PaperMath.Observation.Experiment
