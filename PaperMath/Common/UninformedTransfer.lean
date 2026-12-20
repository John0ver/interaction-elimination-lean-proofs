module

public import PaperMath.Appendix.B6Views
public import PaperMath.Common.StageFee

/-! H.15. Before feedback, at equal expert records the exact same
terminal output is compared under the two observation laws. This
also keeps abandoned paths out of both retained events. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol.Rules
noncomputable section
open scoped Classical
variable {ι β T A E : Type*} (P : Rules ι β T A E)

theorem before_feedback (a : A) (t : T) (e : E) (u v : ℕ → β) (j n : ℕ)
    (H : History β) (o : List (ι × Bool)) (hH : completed H ≤ j)
    (hp : ∀ k, k < j → u k = v k) :
    P.actualTrace a t e u j n H o = P.actualTrace a t e v j n H o := by
  induction n generalizing H o with
  | zero => rfl
  | succ n ih =>
    rw [actualTrace,actualTrace]
    split
    · rfl
    cases P.agent a H o with
    | query i =>
      dsimp only
      split
      · exact congrArg (QueryTree.query i) (funext fun b => ih H (o ++ [(i,b)]) hH)
      · rfl
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ih _ o (by rw [completed_paid]; exact hH)
      · rfl
    | submit b =>
      dsimp only
      split
      · rfl
      · rw [hp (completed H) (by omega)]
        split
        · exact ih _ o (by rw [completed_submitted]; omega)
        · rfl
    | abandon | stall => rfl

theorem weighted_choice (a : A) (t : T) (e : E) (u : ℕ → β) (j n : ℕ)
    (H : History β) (o : List (ι × Bool)) (x y D : ι → Bool)
    (hc : ∀ i, x i ≠ y i → D i = true)
    {p : ι → ℝ} (hp : ∀ i, 1/8 ≤ p i) (hp' : ∀ i, p i ≤ 3/8) :
    (P.actualTrace a t e u j n H o).mean p x (retained D (fun _ => True) (u j)) ≤
      (1/7 : ℝ)^tally D o * (P.actualTrace a t e u j n H o).mean p y
        (retained (fun _ => false) (fun _ => True) (u j)) := by
  induction n generalizing H o with
  | zero => simp [actualTrace,QueryTree.mean_terminal,retained]
  | succ n ih =>
    rw [actualTrace]
    split
    · simp [QueryTree.mean_terminal,retained]
    cases P.agent a H o with
    | query i =>
      dsimp only
      split
      · rw [QueryTree.mean_query,QueryTree.mean_query]
        apply one_query_transfer hp hp' x y D i o (hc i)
        · intro b
          exact QueryTree.mean_nonneg (fun k => by linarith [hp k]) (fun k => by linarith [hp' k])
            y _ _ (fun z => (retained_bounds _ _ _ z).1)
        · exact fun b => ih _ _
      · simp [QueryTree.mean_terminal,retained]
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ih _ _
      · simp [QueryTree.mean_terminal,retained]
    | submit b =>
      dsimp only
      split
      · simp only [QueryTree.mean_terminal,retained]
        split_ifs <;> simp [tally]
      · split
        · exact ih _ _
        · simp [QueryTree.mean_terminal,retained]
    | abandon | stall => simp [QueryTree.mean_terminal,retained]

end
end PaperMath.Transcript.Protocol.Rules
