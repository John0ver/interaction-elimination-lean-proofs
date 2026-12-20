module

public import PaperMath.Common.ObservationCase

/-! B.8. Compare the mass of the same submitted answer under both response laws, before feedback at the target stage. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace Residual

variable {ι β T A E : Type*} (P : Rules ι β T A E)

/-- Test for reaching one *fixed* chosen submission. The previous
submissions, expert record and tapes are held fixed. -/
def hit (u : β) (v : Option (PrefixTrace ι β)) :=
  retained (fun _ => false) (fun _ => True) u v

abbrev keep (D : ι → Bool) (b : β) := retained (ι := ι) D (fun _ => True) b

theorem stage_finite (a : A) (t : T) (e : E) (u : ℕ → β) (j : ℕ)
    (x y D : ι → Bool) (hc : P.Covers j x y D)
    {p : ι → ℝ} (hp : ∀ i, 1/8 ≤ p i) (hp' : ∀ i, p i ≤ 3/8)
    (n : ℕ) (H : History β) (o : List (ι × Bool)) (hH : completed H ≤ j) :
    (P.actualTrace a t e u j n H o).mean p x (keep D (u j)) ≤
      (1/7:ℝ)^tally D o * (P.actualTrace a t e u j n H o).mean p y (hit (u j)) := by
  induction n generalizing H o with
  | zero => simp [Rules.actualTrace,mean_terminal,keep,hit,retained]
  | succ n ih =>
    rw [Rules.actualTrace]
    split
    · simp [mean_terminal,keep,hit,retained]
    cases ha : P.agent a H o with
    | query i =>
      dsimp only
      split
      · rename_i h
        rw [mean_query,mean_query]
        apply Rules.one_query_transfer hp hp' x y D i o (hc H i hH h)
        · intro b
          exact mean_nonneg (fun i => by linarith [hp i]) (fun i => by linarith [hp' i])
            y _ _ (fun v => (retained_bounds _ _ _ v).1)
        · intro b
          exact ih _ _ hH
      · simp [mean_terminal,keep,hit,retained]
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ih _ _ (by rw [completed_paid]; exact hH)
      · simp [mean_terminal,keep,hit,retained]
    | submit b =>
      dsimp only
      split
      · by_cases h : b = u j <;> simp [mean_terminal,keep,hit,retained,h,tally]
      · split
        · exact ih _ _ (by rw [completed_submitted]; omega)
        · simp [mean_terminal,keep,hit,retained]
    | abandon | stall => simp [mean_terminal,keep,hit,retained]

theorem prev_eq (a : A) (t : T) (e : E) (u v : ℕ → β) (j n : ℕ)
    (H : History β) (o : List (ι × Bool)) (hH : completed H ≤ j)
    (hu : ∀ k, k < j → u k = v k) :
    P.actualTrace a t e u j n H o = P.actualTrace a t e v j n H o := by
  induction n generalizing H o with
  | zero => rfl
  | succ n ih =>
    rw [Rules.actualTrace,Rules.actualTrace]
    split
    · rfl
    cases P.agent a H o with
    | query i =>
      dsimp only
      split
      · congr 1
        funext b
        exact ih H _ hH
      · rfl
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ih _ _ (by rw [completed_paid]; exact hH)
      · rfl
    | submit b =>
      dsimp only
      split
      · rfl
      · rw [hu _ (by omega)]
        split
        · exact ih _ _ (by rw [completed_submitted]; omega)
        · rfl
    | abandon | stall => rfl

end Residual

end
end PaperMath.Bridge
