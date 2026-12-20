module

public import PaperMath.Common.BridgeViewAllLower
public import PaperMath.Common.SingletonCharge
public import PaperMath.Common.ReachedViews

/-! H.2. The law of the opening history only depends on earlier bits under a constant record. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy 


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (t : A × E) (x y : Word ι) (j : Fin m)
  (hM : X.M = 0) (he : ∀ i, (X.stage i).val < j.val → x i = y i)

include hM he in
theorem past (l : ℕ) (hl : l < j.val)
    (n : ℕ) (H : Public ι) (o : Reads ι) (hc : completed H ≤ l) (w : Noise ι) :
    (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) l n H o).evaluate (observedBits x) w =
    (X.P.actualTrace t.1 (X.M.mulVec y) t.2 (X.answer y) l n H o).evaluate (observedBits y) w := by
  have eq : X.M.mulVec x = X.M.mulVec y := by simp [hM]
  have hu := earlier_answers X.stage X.u x y j.val he
  induction n generalizing H o w with
  | zero => rfl
  | succ n ih =>
    rw [Rules.actualTrace,Rules.actualTrace]
    have hab : X.P.expertAbandons (X.M.mulVec x) t.2 H =
        X.P.expertAbandons (X.M.mulVec y) t.2 H := by rw [eq]
    rw [hab]
    split
    · rfl
    cases ha : X.P.agent t.1 H o with
    | query i =>
      dsimp only
      split
      · rename_i hi
        have hs : (X.stage i).val = completed H := X.localQueries H i hi
        have hx := (observedBits_eq_iff x y i).mpr (he i (by omega))
        simp only [QueryTree.evaluate,hx]
        exact ih _ _ hc _
      · rfl
    | sendBit b =>
      dsimp only
      split
      · exact ih _ _ (by rwa [completed_paid]) _
      · rfl
    | takeExpertBit =>
      dsimp only
      split
      · have hb : X.P.expertBit (X.M.mulVec x) t.2 H =
            X.P.expertBit (X.M.mulVec y) t.2 H := by rw [eq]
        rw [hb]
        exact ih _ _ (by rwa [completed_paid]) _
      · rfl
    | submit v =>
      dsimp only
      split
      · rfl
      rw [show X.answer x (completed H) = X.answer y (completed H) from hu _ (by omega)]
      split
      · exact ih _ _ (by rw [completed_submitted]; omega) _
      · rfl
    | abandon | stall => rfl

include hM he in
theorem past_arrival (w : Noise ι) :
    arrival X (t,w) x j.val = arrival X (t,w) y j.val := by
  cases hj : j.val with
  | zero => rfl
  | succ l =>
    have hs (n) : X.tr n (t,w) x l = X.tr n (t,w) y l :=
      past X t x y j hM he l (by omega) n [] [] (by simp [completed]) w
    apply Option.ext
    intro q
    rw [next_iff,next_iff]
    simp only [hs,show X.answer x l = X.answer y l from
      earlier_answers X.stage X.u x y j.val he l (by omega)]

include hM he in
theorem past_key (z : Sample A E ι) : key X z j x = key X z j y := by
  rw [key_eq]
  refine ⟨?_,past_arrival X z.1 x y j hM he z.2⟩
  funext i
  simp only [Experiment.earlier]
  split
  · exact he i ‹_›
  · rfl

include hM in
theorem flip_key (z : Sample A E ι) (i : ι) (hi : X.stage i = j) :
    key X z j (changeBit i x) = key X z j x := by
  apply past_key X _ _ j hM
  intro k hk
  exact (change_other x i k (by rintro rfl; rw [hi] at hk; omega)).symm

end Single

end
end PaperMath.Bridge
