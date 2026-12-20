module

public import PaperMath.Common.BridgeLabelStop

/-! E.2. Finite-prefix likelihood inequality with weight 7 raised to minus the number of differing responses. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

open scoped _root_.PaperMath.Bridge.Dual
open ViewTest.Opening.EndView

abbrev Space (A E ι : Type*) := Dual.Card (A × E) ι

def readTest (f : Space A E ι → ℝ) (t : A × E)
    (v : Option (Dual.Log ι × Reads ι)) :=
  f (t,v.map fun u => ⟨u.1,u.2⟩)

def weighted (D : ι → Bool) (f : Space A E ι → ℝ) (r : Space A E ι) :=
  Dual.attenuation D r * f r

/-- Conditional on both private variables, the likelihood bound up to
any finite horizon follows by multiplying the one-response inequalities. -/
theorem horizon (j : ℕ) (D : ι → Bool)
    (ha : ∀ e H, X.P.expertAbandons (X.M.mulVec x) e H =
      X.P.expertAbandons (X.M.mulVec y) e H)
    (hb : ∀ e H, X.P.expertBit (X.M.mulVec x) e H = X.P.expertBit (X.M.mulVec y) e H)
    (hu : ∀ k, k < j → X.answer x k = X.answer y k)
    (hc : X.P.Covers j (observedBits x) (observedBits y) D)
    (t : A × E) (f : Space A E ι → ℝ) (hf : ∀ r, 0 ≤ f r)
    (h0 : ∀ a, f (a,none) = 0)
    (n : ℕ) (H : Dual.Log ι) (o : Reads ι) (hH : completed H ≤ j) :
    (endings X t x j n H o).mean X.p (observedBits x) (readTest (weighted D f) t) ≤
      (1/7:ℝ)^tally D o *
        (endings X t y j n H o).mean X.p (observedBits y) (readTest f t) := by
  induction n generalizing H o with
  | zero => simp [endings,mean_terminal,readTest,weighted,h0]
  | succ n ih =>
    rw [endings,endings,ha]
    split
    · simp [mean_terminal,readTest,weighted,Dual.attenuation,Dual.stoppedCount]
    cases X.P.agent t.1 H o with
    | query i =>
      dsimp only
      split
      · rename_i hi
        rw [mean_query,mean_query]
        apply Rules.one_query_transfer X.low X.high (observedBits x) (observedBits y)
          D i o (hc H i hH hi)
        · intro b
          exact mean_nonneg X.nonnegative X.le_one _ _ _ (fun _ => hf _)
        · intro b
          exact ih _ _ hH
      · simp [mean_terminal,readTest,weighted,h0]
    | sendBit b =>
      dsimp only
      split
      · exact ih _ _ (by rwa [completed_paid])
      · simp [mean_terminal,readTest,weighted,h0]
    | takeExpertBit =>
      dsimp only
      split
      · rw [hb]
        exact ih _ _ (by rwa [completed_paid])
      · simp [mean_terminal,readTest,weighted,h0]
    | submit b =>
      dsimp only
      by_cases he : completed H = j
      · simp only [he,true_or,↓reduceIte]
        simp [mean_terminal,readTest,weighted,Dual.attenuation,Dual.stoppedCount]
      rw [hu _ (by omega)]
      split
      · simp [mean_terminal,readTest,weighted,Dual.attenuation,Dual.stoppedCount]
      · exact ih _ _ (by rw [completed_submitted]; omega)
    | abandon => simp [mean_terminal,readTest,weighted,Dual.attenuation,Dual.stoppedCount]
    | stall => simp [mean_terminal,readTest,weighted,h0]

end EqualLabels

end
end PaperMath.Bridge
