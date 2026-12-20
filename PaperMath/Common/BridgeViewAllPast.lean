module

public import PaperMath.Common.BridgeViewRoute

/-! Starting views never use any coordinates of the current or later noise arrays. -/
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

variable (t : A × E) (x : Word ι) (j : Fin m) (w w' : Noise ι)

def samePast : Prop := ∀ n i, (X.stage i).val < j.val → w n i = w' n i

theorem previous (h : samePast X j w w') (l : ℕ) (hl : l < j.val)
    (n : ℕ) (H : Public ι) (o : Reads ι) (hc : completed H ≤ l) :
    (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) l n H o).evaluate (observedBits x) w =
    (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) l n H o).evaluate (observedBits x) w' := by
  induction n generalizing H o w w' with
  | zero => rfl
  | succ n ih =>
    rw [Rules.actualTrace]
    split
    · rfl
    cases ha : X.P.agent t.1 H o with
    | query i =>
      dsimp only
      split
      · rename_i hi
        have hs : (X.stage i).val = completed H := X.localQueries H i hi
        simp only [QueryTree.evaluate,h 0 i (by omega)]
        exact ih _ _ (fun u a ha => h (u+1) a ha) _ _ hc
      · rfl
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ih _ _ h _ _ (by rwa [completed_paid])
      · rfl
    | submit v =>
      dsimp only
      split
      · rfl
      split
      · exact ih _ _ h _ _ (by rw [completed_submitted]; omega)
      · rfl
    | abandon | stall => rfl

theorem previous_arrival (h : samePast X j w w') :
    arrival X (t,w) x j.val = arrival X (t,w') x j.val := by
  cases hj : j.val with
  | zero => rfl
  | succ l =>
    have hs (n) : X.tr n (t,w) x l = X.tr n (t,w') x l :=
      previous X t x j w w' h l (by omega) n [] [] (by simp [completed])
    apply Option.ext
    intro q
    rw [next_iff,next_iff]
    simp only [hs]

theorem key_past (h : samePast X j w w') : key X (t,w) j = key X (t,w') j := by
  funext y u
  simp only [key,previous_arrival X t _ j w w' h]

/-- The actual conditional distribution and both lists are invariant
under every modification of the current and future noise arrays. -/
theorem slice_past (h : samePast X j w w') (hb : stageWidth X.stage j ≤ 4) :
    slice X (t,w) j x hb = slice X (t,w') j x hb := by
  have hq : state X (t,w) j x = state X (t,w') j x := by
    simp only [state,previous_arrival X t x j w w' h]
  simp only [slice,key_past X t j w w' h,hq]

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
