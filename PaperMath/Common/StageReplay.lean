module

public import PaperMath.Common.PaidHistory

/-! B.41, reconstruction before the first paid bit. At an earlier query
the hidden bit is already known from the earlier truths. A paid expert bit
is recovered from its position in the common raw paid word. No later truth
or current-stage observation is used. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open Transcript Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)
  (a : A) (e : E) (j : Fin m)

theorem initial_piece (k : ℕ) (H : Public ι) (o : List (ι × Bool)) (hH : completed H ≤ j.val)
    (w : ℕ → ι → Bool) (x : ι → ZMod 2) (L : Public ι) (u : List (ι × Bool))
    (hx : (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o).evaluate
      (observedBits x) w = some (.chosen (X.answer x j.val) L u)) :
    H <+: L := by
  obtain ⟨tail,he,_,_⟩ := (X.P.actualTrace_allOutputs a (X.M.mulVec x) e (X.answer x)
    j.val k H o hH).evaluate _ w _ hx
  exact ⟨tail,he.symm⟩

theorem recover_expert_bit (k : ℕ) (H : Public ι) (o : List (ι × Bool)) (hH : completed H ≤ j.val)
    (w : ℕ → ι → Bool) (x : ι → ZMod 2) (L : Public ι) (u : List (ι × Bool))
    (T : List Bool) (ht : paidWord L <+: T)
    (hx : (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k
      (H ++ [.paid .expert (X.P.expertBit (X.M.mulVec x) e H)]) o).evaluate
      (observedBits x) w = some (.chosen (X.answer x j.val) L u)) :
    paidWord H ++ [X.P.expertBit (X.M.mulVec x) e H] <+: T := by
  have h := X.initial_piece a e j k _ o (by rw [completed_paid]; exact hH) w x L u hx
  have hh := (paid_prefix h).trans ht
  rw [paid_append] at hh
  exact hh

theorem common_free_history (x y : ι → ZMod 2)
    (he : ∀ i, (X.stage i).val < j.val → x i = y i)
    (L K : Public ι) (u v : List (ι × Bool)) (T : List Bool)
    (hL : opening j.val L) (hK : opening j.val K)
    (hl : paidWord L <+: T) (hk : paidWord K <+: T)
    (n : ℕ) (H : Public ι) (o : List (ι × Bool)) (hH : completed H ≤ j.val) (w : ℕ → ι → Bool)
    (hx : (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val n H o).evaluate
      (observedBits x) w = some (.chosen (X.answer x j.val) L u))
    (hy : (X.P.actualTrace a (X.M.mulVec y) e (X.answer y) j.val n H o).evaluate
      (observedBits y) w = some (.chosen (X.answer y j.val) K v)) :
    L = K := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at hx
  | succ n ih =>
    rcases hH.eq_or_lt with hj | hj
    · exact (hL.2 H (X.initial_piece a e j _ _ _ hj.le _ _ _ _ hx) hj).symm.trans
        (hK.2 H (X.initial_piece a e j _ _ _ hj.le _ _ _ _ hy) hj)
    rw [Rules.actualTrace] at hx hy
    split at hx
    · contradiction
    split at hy
    · contradiction
    cases hd : X.P.agent a H o with
    | query i =>
      simp only [hd] at hx hy
      by_cases hi : X.P.allowed H i = true
      · have hs : (X.stage i).val = completed H := X.localQueries H i hi
        have hbit := (observedBits_eq_iff x y i).mpr (he i (hs.trans_lt hj))
        rw [ite_eq_left hi,QueryTree.evaluate,hbit] at hx
        rw [ite_eq_left hi,QueryTree.evaluate] at hy
        exact ih _ _ hj.le _ hx hy
      · simp [hi,QueryTree.evaluate] at hx
    | sendBit b =>
      simp only [hd] at hx hy
      split at hx
      · rename_i hp
        rw [ite_eq_left hp] at hy
        exact ih _ _ (by rw [completed_paid]; exact hj.le) _ hx hy
      · contradiction
    | takeExpertBit =>
      simp only [hd] at hx hy
      split at hx
      · rename_i hp
        rw [ite_eq_left hp] at hy
        have hbit := same_next_bit (X.recover_expert_bit a e j n H o hj.le w x L u T hl hx)
          (X.recover_expert_bit a e j n H o hj.le w y K v T hk hy)
        rw [hbit] at hx
        exact ih _ _ (by rw [completed_paid]; exact hj.le) _ hx hy
      · contradiction
    | submit b =>
      simp only [hd,ite_eq_right hj.ne] at hx hy
      split at hx
      · split at hy
        · exact ih _ _ (by rw [completed_submitted]; exact hj) _ hx hy
        · contradiction
      · contradiction
    | abandon | stall => simp [hd,QueryTree.evaluate] at hx

end
end PaperMath.Observation.Experiment
