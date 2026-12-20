module

public import PaperMath.Common.BridgeSinglePast

/-! H.2. From an opening with a singleton block, the two laws before feedback depend on the hidden word only through that bit. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy 


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (t : A × E) (j : Fin m) (i : ι) (hM : X.M = 0)
  (hs : Function.Bijective X.stage) (hi : X.stage i = j)
  (x y : Word ι) (he : x i = y i)

include hM hs hi he in
theorem local_law (f : Result ι → ℝ) (g : State ι → ℝ) (k : ℕ)
    (H : Public ι) (o : Reads ι) (hc : completed H = j.val) :
    fresh X t x j.val k H o f = fresh X t y j.val k H o f ∧
    avg X t x j.val k H o g = avg X t y j.val k H o g := by
  have eq : X.M.mulVec x = X.M.mulVec y := by simp [hM]
  unfold fresh avg
  induction k generalizing H o with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Rules.actualTrace,Rules.actualTrace,endings,endings]
    have hab : X.P.expertAbandons (X.M.mulVec x) t.2 H =
        X.P.expertAbandons (X.M.mulVec y) t.2 H := by rw [eq]
    rw [hab]
    split
    · exact ⟨rfl,rfl⟩
    cases ha : X.P.agent t.1 H o with
    | query a =>
      dsimp only
      split
      · rename_i h
        have ha' : a = i := hs.1 (Fin.ext ((X.localQueries H a h).trans
          (hc.trans (congrArg Fin.val hi.symm))))
        have hx := (observedBits_eq_iff x y a).mpr (by rw [ha']; exact he)
        simp only [mean_query,hx]
        constructor
        · apply Finset.sum_congr rfl
          intro b _
          rw [(ih H (o ++ [(a,b)]) hc).1]
        · apply Finset.sum_congr rfl
          intro b _
          rw [(ih H (o ++ [(a,b)]) hc).2]
      · exact ⟨rfl,rfl⟩
    | sendBit b =>
      dsimp only
      split
      · exact ih _ _ (by rwa [completed_paid])
      · exact ⟨rfl,rfl⟩
    | takeExpertBit =>
      dsimp only
      split
      · have hb : X.P.expertBit (X.M.mulVec x) t.2 H =
            X.P.expertBit (X.M.mulVec y) t.2 H := by rw [eq]
        rw [hb]
        exact ih _ _ (by rwa [completed_paid])
      · exact ⟨rfl,rfl⟩
    | submit v =>
      simp only [hc,↓reduceIte,true_or,mean_terminal,and_self]
    | abandon | stall => exact ⟨rfl,rfl⟩

include hs hi he in
theorem local_answer : X.answer x j.val = X.answer y j.val := by
  apply (blockAnswer_eq_iff X.stage X.u x y j.val).mpr
  intro a ha
  rw [hs.1 ((Fin.ext ha).trans hi.symm)]
  exact he
end Single

end
end PaperMath.Bridge
