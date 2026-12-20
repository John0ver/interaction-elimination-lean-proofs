module

public import PaperMath.Common.BridgeViewPairPosterior
public import PaperMath.Common.BridgeViewFresh

/-! B.51. The conditional finite-horizon mean is the integral on the corresponding single-root marginal. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

open Observation Observation.Experiment ViewTest.Opening

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (z : Sample A E ι) (j : Fin m)

variable (x y : Word ι) (k : ℕ) (F : Word ι → Result ι → ℝ)

def response (b : Word ι × Stream ι) : ℝ :=
  value X z.1 b.1 j.val k (old X z j x) (privateReads X z j x) (F b.1) b.2

theorem measurable_response : Measurable (response X z j x k F) := by
  apply measurable_from_prod_countable_right
  intro w
  exact (value_measurable X w j.val k (old X z j x) (privateReads X z j x) (F w)).comp
    (measurable_const.prodMk measurable_id)

/-- The terminal values at this fixed horizon have finite range, even
when the payoff has no global bound on all possible transcripts. -/
theorem integrable_response : Integrable (response X z j x k F) (oneRun X z j x) := by
  let T (w : Word ι) := X.P.actualTrace z.1.1 (X.M.mulVec w) z.1.2 (X.answer w) j.val k
    (old X z j x) (privateReads X z j x)
  let g (v : Σ w : Word ι, Fin (T w).depth → ι → Bool) :=
    ‖F v.1 (realizeFinite (observedBits v.1) (T v.1).depth (T v.1) v.2)‖
  obtain ⟨M,hM⟩ := (Set.finite_range g).bddAbove
  apply Integrable.of_bound (measurable_response X z j x k F).aestronglyMeasurable M
  apply Eventually.of_forall
  intro b
  unfold response value
  rw [← realizeStream_eq_evaluate]
  exact hM ⟨⟨b.1,TranscriptNoise.initialSegment (T b.1).depth b.2⟩,rfl⟩

/-- Average the same continuation over the actual marginal of the experiment. -/
theorem integral_response (hk : key X z j x = key X z j y) :
    (∫ b, response X z j y k F b ∂oneRun X z j y) =
      ∫ w, fresh X z.1 w j.val k (old X z j x) (privateReads X z j x) (F w)
        ∂posterior X z j y := by
  have hi : Integrable (response X z j y k F) ((posterior X z j y).prod X.noise) :=
    integrable_response X z j y k F
  refine (integral_prod _ hi).trans ?_
  simp only [response,fresh_eq,old,privateReads,(same_state X z j y x hk).1]

end PairLaw
end ViewTest

end
end PaperMath.Bridge
