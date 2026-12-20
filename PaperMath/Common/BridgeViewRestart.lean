module

public import PaperMath.Common.BridgeViewFresh

/-! Monotonicity of the finite continuation tests and the payoff after one more successful submission. -/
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

variable (t : A × E) (x : Word ι) (j : ℕ) (H : Public ι) (o : List (ι × Bool))
  (f : Result ι → ℝ)

theorem increasing (hf : ∀ r, 0 ≤ f r) (hp : f (some .pending) = 0) :
    Monotone fun k => fresh X t x j k H o f := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing H o with
  | zero =>
    rw [fresh,Rules.actualTrace,mean_terminal,hp]
    exact mean_nonneg X.nonnegative X.le_one _ _ _ hf
  | succ n ih =>
    unfold fresh
    conv_lhs => rw [Rules.actualTrace]
    conv_rhs => rw [Rules.actualTrace]
    split
    · exact le_rfl
    cases ha : X.P.agent t.1 H o with
    | query i =>
      dsimp only
      split
      · rw [mean_query,mean_query]
        exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _ _)
          (responseMass_nonneg (X.nonnegative i) (X.le_one i) _ _)
      · exact le_rfl
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ih _ _
      · exact le_rfl
    | submit b =>
      dsimp only
      split
      · exact le_rfl
      split
      · exact ih _ _
      · exact le_rfl
    | abandon | stall => exact le_rfl

theorem local_increasing (F : Payoff ι m) (hF : ∀ j x H r, 0 ≤ F j x H r)
    (hp : ∀ j x H, F j x H (some .pending) = 0) (v : Point A E ι m) :
    Monotone fun k => localMean X k F v := by
  intro k l hkl
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro y
  exact increasing X _ _ _ _ _ _ (hF _ _ _) (hp _ _ _) hkl

/-- A bounded test of the stopped public and observation lists,
supported on the correct submission. -/
structure Test (v : BlockAnswer ι) (M : ℝ) where
  reward : Result ι → ℝ
  bounds : ∀ r, 0 ≤ reward r ∧ reward r ≤ M
  support : ∀ r, (∀ K u, r ≠ some (.chosen v K u)) → reward r = 0

namespace Test

omit [Fintype ι]
variable {v : BlockAnswer ι} {M : ℝ} (D : Test v M)

theorem pending : D.reward (some .pending) = 0 := D.support _ (by simp)
theorem none : D.reward Option.none = 0 := D.support _ (by simp)
include D in
theorem positive : 0 ≤ M := (D.bounds Option.none).1.trans (D.bounds Option.none).2

theorem wrong (u : BlockAnswer ι) (K : Public ι) (r : List (ι × Bool)) (h : u ≠ v) :
    D.reward (some (.chosen u K r)) = 0 := D.support _ (by simp [h])

end Test

variable {M : ℝ} (k : ℕ) (D : Test (X.answer x (j+1)) M)

/-- At a correct submission, start the test of the next block with
a fresh sequence of responses. -/
def restart : Test (X.answer x j) M where
  reward
    | some (.chosen u K r) =>
        if u = X.answer x j then fresh X t x (j+1) k (K ++ [.submitted u]) r D.reward else 0
    | _ => 0
  bounds r := by
    have h := D.positive
    cases r with
    | none => exact ⟨le_rfl,h⟩
    | some r =>
      cases r with
      | pending => exact ⟨le_rfl,h⟩
      | chosen u K r =>
        dsimp only
        split
        · exact fresh_bounds X _ _ _ _ _ _ _ D.bounds
        · exact ⟨le_rfl,h⟩
  support r hr := by
    cases r with
    | none => rfl
    | some r =>
      cases r with
      | pending => rfl
      | chosen u K r =>
        have h : u ≠ X.answer x j := fun he => hr K r (by rw [he])
        simp [h]

end Opening
end ViewTest

end
end PaperMath.Bridge
