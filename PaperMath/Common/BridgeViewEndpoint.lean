module

public import PaperMath.Common.BridgeViewFresh
public import PaperMath.Common.BridgeClasses

/-! A correct intermediate history is a prefix of the endpoint even on a path that fails later. -/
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

variable (t : A × E) (x : Word ι) (n : ℕ) (H : Public ι) (o : List (ι × Bool))
  (w : ℕ → ι → Bool) {L : Public ι} {u : List (ι × Bool)}

theorem extends_stop (hs : Path.stop (observedBits x) X.P t.1 (X.M.mulVec x) t.2
    (X.answer x) (m-1) n H o w = some (L,u)) : H <+: L := by
  induction n generalizing H o w with
  | zero => contradiction
  | succ n ih =>
    rw [Path.stop] at hs
    split at hs
    · cases hs; simp
    cases ha : X.P.agent t.1 H o with
    | query i =>
      simp only [ha] at hs
      split at hs
      · exact ih _ _ _ hs
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [ha] at hs
      split at hs
      · exact List.IsPrefix.trans ⟨_,rfl⟩ (ih _ _ _ hs)
      · contradiction
    | submit b =>
      simp only [ha] at hs
      split at hs
      · cases hs; simp
      · exact List.IsPrefix.trans ⟨_,rfl⟩ (ih _ _ _ hs)
    | abandon => simp only [ha] at hs; cases hs; simp
    | stall => simp [ha] at hs

theorem prefix_stop (j : Fin m) (K : Public ι) (r : List (ι × Bool))
    (hc : completed H ≤ j.val)
    (he : (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) j.val n H o).evaluate
      (observedBits x) w = some (.chosen (X.answer x j.val) K r))
    (hs : Path.stop (observedBits x) X.P t.1 (X.M.mulVec x) t.2 (X.answer x)
      (m-1) n H o w = some (L,u)) : K <+: L := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    have hpre := extends_stop X t x _ _ _ _ hs
    rw [Rules.actualTrace] at he
    rw [Path.stop] at hs
    split at he
    · contradiction
    rename_i h
    rw [ite_eq_right h] at hs
    cases ha : X.P.agent t.1 H o with
    | query i =>
      simp only [ha] at he hs
      split at he
      · rename_i hi
        rw [ite_eq_left hi] at hs
        rw [QueryTree.evaluate] at he
        exact ih _ _ _ hc he hs
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [ha] at he hs
      split at he
      · rename_i hi
        rw [ite_eq_left hi] at hs
        exact ih _ _ _ (by rwa [completed_paid]) he hs
      · contradiction
    | submit b =>
      simp only [ha] at he hs
      split at he
      · rw [QueryTree.evaluate] at he
        cases he
        exact hpre
      · rename_i hne
        split at he
        · rename_i heq
          rw [ite_eq_right (by simp [heq,show completed H ≠ m-1 by omega])] at hs
          exact ih _ _ _ (by rw [completed_submitted]; omega) he hs
        · contradiction
    | abandon | stall => simp [ha,QueryTree.evaluate] at he

variable (C : X.Ledger) (z : Sample A E ι)

/-- Every reached correct submission, including one followed by
failure, is a prefix of the same path's terminal public history. -/
theorem prefix_endpoint (hl : endpoint C x z L)
    (j : Fin m) (K : Public ι) (r : List (ι × Bool))
    (he : X.tr n z x j.val = some (.chosen (X.answer x j.val) K r)) :
    K <+: L := by
  obtain ⟨_,d,hd⟩ := hl
  apply prefix_stop X z.1 x (max n d) [] [] z.2 (u := C.reads x z) j K r (by simp [completed])
  · exact X.P.chosen_stable _ _ _ _ _ n _ (le_max_left _ _) _ _ _ _ _ _ _ he
  exact Path.stable _ _ _ _ _ _ _ d _ _ _ _ hd (le_max_right _ _)

end Opening
end ViewTest

end
end PaperMath.Bridge
