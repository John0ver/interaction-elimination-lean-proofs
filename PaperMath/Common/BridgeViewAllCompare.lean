module

public import PaperMath.Common.BridgeViewAllPay

/-! Compare resampling after a correct predecessor with the original bounded terminal statistic. -/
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

variable (t : A × E) (x : Word ι) (j : ℕ) {M : ℝ} (D : Pay ι M)
  (k n : ℕ) (H : Public ι) (o : Reads ι)

/-- Through any correct predecessor, a restart includes every outcome
already stopped at horizon n if k ≥ n. Outcomes before opening pay zero. -/
theorem compare (hc : completed H ≤ j) :
    fresh X t x j n H o (more X t x j D k).reward ≤ avg X t x (j+1) (k+n) H o D.g ∧
    (n ≤ k → avg X t x (j+1) n H o D.g ≤
      fresh X t x j n H o (more X t x j D k).reward) := by
  induction n generalizing H o with
  | zero =>
    constructor
    · rw [fresh,Rules.actualTrace,mean_terminal,Test.pending]
      exact (avg_bounds X t x _ _ _ _ _ D.bounds).1
    · intro _
      simp only [fresh,Rules.actualTrace,mean_terminal,Test.pending,avg,endings,test,le_refl]
  | succ n ih =>
    have mon (K r) := avg_mono X t x (j+1) D K r
    have hne : completed H ≠ j+1 := by omega
    unfold fresh avg
    rw [Nat.add_succ]
    simp only [Rules.actualTrace,endings]
    split
    · simp [mean_terminal,Test.none,test,hne]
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
      · simp [mean_terminal,Test.none,test]
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ⟨(ih _ _ (by rwa [completed_paid])).1,
          fun h => (ih _ _ (by rwa [completed_paid])).2 (by omega)⟩
      · simp [mean_terminal,Test.none,test]
    | submit b =>
      by_cases he : completed H = j
      · by_cases hv : b = X.answer x j
        · subst b
          simp only [he,ne_eq,not_true_eq_false,false_or,↓reduceIte,mean_terminal,more,
            show j ≠ j+1 by omega]
          exact ⟨mon _ _ (Nat.le_add_right k n),fun h => mon _ _ (by omega)⟩
        · simp [he,hv,mean_terminal,test,more]
      · by_cases hv : b = X.answer x (completed H)
        · subst b
          have h' : completed (H ++ [.submitted (X.answer x (completed H))]) ≤ j := by rw [completed_submitted]; omega
          simp only [he,hne,ne_eq,not_true_eq_false,false_or,↓reduceIte]
          exact ⟨(ih _ o h').1,fun h => (ih _ o h').2 (by omega)⟩
        · simp [he,hv,hne,mean_terminal,Test.none,test]
    | abandon | stall => simp [mean_terminal,Test.none,Test.pending,test,hne]

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
