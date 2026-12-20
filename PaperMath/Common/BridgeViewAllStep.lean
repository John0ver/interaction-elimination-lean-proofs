module

public import PaperMath.Common.BridgeViewAllPath
public import PaperMath.Common.BridgeViewAllCompare

/-! Bound the opening expectation by the complete stage charge, with a matching comparison from below. -/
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

variable (x : Word ι) (j : ℕ) {M : ℝ} (D : Pay ι M) (k : ℕ)

/-- The restart preserves all outcomes on or before the original
horizon, since only the continuation is cut off. -/
theorem from_path :
    (∫ z, path X x j D k z ∂X.μ) ≤ ∫ z, seen X x j D k z ∂X.μ := by
  cases j with
  | zero => exact (seen_zero X x D k).ge
  | succ j =>
    rw [seen_succ]
    let L := preceding X x j D k
    have hl := more_measurable X x j D k
    apply le_trans _ (le_final X x j k L hl)
    rw [path_integral, fixed_integral X x j L hl k]
    exact integral_mono (avg_int X x (j+1) D k) (fixed_int X x j L hl k) fun t =>
      (compare X t x j D k k [] [] (by simp [completed])).2 le_rfl

/-- Any uniform upper bound on the expected original stage charge
also bounds the expected charge after restarting at that stage. -/
theorem seen_upper {B : ℝ} (h : ∀ n, (∫ z, path X x j D n z ∂X.μ) ≤ B) :
    (∫ z, seen X x j D k z ∂X.μ) ≤ B := by
  cases j with
  | zero => exact (seen_zero X x D k).le.trans (h k)
  | succ j =>
    rw [seen_succ]
    let L := preceding X x j D k
    have hl := more_measurable X x j D k
    apply le_of_tendsto (outcome_limit X x j L hl)
    apply Eventually.of_forall
    intro n
    apply le_trans _ (h (k+n))
    rw [fixed_integral X x j L hl n,path_integral]
    exact integral_mono (fixed_int X x j L hl n) (avg_int X x (j+1) D (k+n))
      fun t => (compare X t x j D k n [] [] (by simp [completed])).1

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
