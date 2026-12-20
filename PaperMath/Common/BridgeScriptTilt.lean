module

public import PaperMath.Common.BridgeScriptRecord

/-! B.16. Finite-prefix likelihood comparison for every nonnegative test of the entire retained record. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} (P : Rules ι β T A E)

def discount (D : ι → Bool) (r : Record A ι β) : ℝ := (1/7:ℝ)^tally D r.2.reads

def tilt (D : ι → Bool) (f : Record A ι β → ℝ) (r : Record A ι β) := discount D r * f r

def payoff (f : Record A ι β → ℝ) (a : A) : Option (Note ι β) → ℝ
  | none => 0
  | some r => f (a,r)

def reward (π : History β) (f : Record A ι β → ℝ) (a : A) (v : Option (PrefixTrace ι β)) :=
  payoff f a (mark π v)

theorem reward_nn (π : History β) {f : Record A ι β → ℝ} (hf : ∀ r, 0 ≤ f r)
    (a : A) (v : Option (PrefixTrace ι β)) : 0 ≤ reward π f a v := by
  rw [reward]
  cases mark π v with
  | none => exact le_rfl
  | some r => exact hf (a,r)

/-- Compare the *same* scripted tree under the two response laws. Each
changed response incurs its factor exactly once on the prefix. -/
theorem finite_tilt (a : A) (t : T) (e : E) (u : ℕ → β) (j : ℕ)
    (π : History β) (x y D : ι → Bool) (hc : P.Covers j x y D)
    {p : ι → ℝ} (hp : ∀ i, 1/8 ≤ p i) (hp' : ∀ i, p i ≤ 3/8)
    (f : Record A ι β → ℝ) (hf : ∀ r, 0 ≤ f r)
    (n : ℕ) (H : History β) (o : List (ι × Bool)) (hH : completed H ≤ j) :
    (P.actualTrace a t e u j n H o).mean p x (reward π (tilt D f) a) ≤
      (1/7:ℝ)^tally D o * (P.actualTrace a t e u j n H o).mean p y (reward π f a) := by
  induction n generalizing H o with
  | zero => simp [Rules.actualTrace,mean_terminal,reward,mark,payoff]
  | succ n ih =>
    rw [Rules.actualTrace]
    split
    · simp [mean_terminal,reward,mark,payoff]
    cases ha : P.agent a H o with
    | query i =>
      dsimp only
      split
      · rename_i h
        rw [mean_query,mean_query]
        apply Rules.one_query_transfer hp hp' x y D i o (hc H i hH h)
        · intro b
          exact mean_nonneg (fun i => by linarith [hp i]) (fun i => by linarith [hp' i])
            y _ _ (reward_nn _ hf a)
        · intro b
          exact ih _ _ hH
      · simp [mean_terminal,reward,mark,payoff]
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ih _ _ (by rw [completed_paid]; exact hH)
      · simp [mean_terminal,reward,mark,payoff]
    | submit b =>
      dsimp only
      split
      · by_cases hh : H = π <;> simp [mean_terminal,reward,mark,payoff,hh,tilt,discount]
      · split
        · exact ih _ _ (by rw [completed_submitted]; omega)
        · simp [mean_terminal,reward,mark,payoff]
    | abandon | stall => simp [mean_terminal,reward,mark,payoff]

end ScriptLaw

end
end PaperMath.Bridge
