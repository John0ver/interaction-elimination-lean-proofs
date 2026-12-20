module

public import PaperMath.Common.BridgeViewRestart

/-! Coupling successive stages by comparing the finite cutoffs of the same protocol. -/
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

variable (t : A × E) (x : Word ι) (j : ℕ) {M : ℝ} (D : Test (X.answer x (j+1)) M)
  (k n : ℕ) (H : Public ι) (o : List (ι × Bool))

/-- Allow n steps to complete the preceding block, then k steps
for the new block. This includes every success by horizon n if k ≥ n,
and excludes every success after horizon k+n. -/
theorem restart_bounds (hc : completed H ≤ j) :
    fresh X t x j n H o (restart X t x j k D).reward ≤
      fresh X t x (j+1) (k+n) H o D.reward ∧
    (n ≤ k → fresh X t x (j+1) n H o D.reward ≤
      fresh X t x j n H o (restart X t x j k D).reward) := by
  induction n generalizing H o with
  | zero =>
    constructor
    · rw [fresh,Rules.actualTrace,mean_terminal,Test.pending]
      exact (fresh_bounds X t x _ _ _ _ _ D.bounds).1
    · intro _
      simp only [fresh,Rules.actualTrace,mean_terminal,Test.pending,le_refl]
  | succ n ih =>
    have mon (K r) := increasing X t x (j+1) K r D.reward (fun b => (D.bounds b).1) D.pending
    unfold fresh
    rw [Nat.add_succ]
    simp only [Rules.actualTrace]
    split
    · simp [mean_terminal,Test.none]
    cases ha : X.P.agent t.1 H o with
    | query i =>
      dsimp only
      split
      · simp only [mean_query]
        refine ⟨Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (ih H (o ++ [(i,b)]) hc).1 (responseMass_nonneg (X.nonnegative i) (X.le_one i) _ _),?_⟩
        intro h
        exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          ((ih H (o ++ [(i,b)]) hc).2 (by omega))
          (responseMass_nonneg (X.nonnegative i) (X.le_one i) _ _)
      · simp [mean_terminal,Test.none]
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ⟨(ih _ _ (by rwa [completed_paid])).1,
          fun h => (ih _ _ (by rwa [completed_paid])).2 (by omega)⟩
      · simp [mean_terminal,Test.none]
    | submit b =>
      have hne : completed H ≠ j+1 := by omega
      simp only [hne,↓reduceIte]
      by_cases he : completed H = j
      · by_cases hv : b = X.answer x j
        · subst b
          simp only [he,↓reduceIte,mean_terminal,restart]
          exact ⟨mon _ _ (Nat.le_add_right k n),fun h => mon _ _ (by omega)⟩
        · simp [he,hv,mean_terminal,Test.none,restart]
      · simp only [he,↓reduceIte]
        split
        · have h' : completed (H ++ [.submitted b]) ≤ j := by rw [completed_submitted]; omega
          exact ⟨(ih _ o h').1,fun h => (ih _ o h').2 (by omega)⟩
        · simp [mean_terminal,Test.none]
    | abandon | stall => simp [mean_terminal,Test.none,Test.pending]

end Opening
end ViewTest

end
end PaperMath.Bridge
