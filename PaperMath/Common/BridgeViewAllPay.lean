module

public import PaperMath.Common.BridgeViewAllMeasurable

/-! Bounded payoffs of any terminal record at the target stage, with monotonicity in the truncation. -/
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

structure Pay (ι : Type*) (M : ℝ) where
  g : State ι → ℝ
  bounds : ∀ q, 0 ≤ g q ∧ g q ≤ M

variable (t : A × E) (x : Word ι) (j : ℕ) {M : ℝ} (D : Pay ι M)
  (k n : ℕ) (H : Public ι) (o : Reads ι)

theorem stage_int : Integrable
    (fun w => test j D.g (stopped X t x j n H o w)) X.noise := by
  apply (integrable_const M).mono'
  · exact ((stopped_measurable X x j n H o (test j D.g)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  rw [Real.norm_of_nonneg (test_bounds j D.g D.bounds _).1]
  exact (test_bounds j D.g D.bounds _).2

theorem avg_mono : Monotone fun d => avg X t x j d H o D.g := by
  intro a b hab
  simp only [avg_eq]
  apply integral_mono (stage_int X t x j D a H o) (stage_int X t x j D b H o)
  intro w
  dsimp only
  cases h : stopped X t x j a H o w with
  | none => exact (test_bounds j D.g D.bounds _).1
  | some q =>
    have he : stopped X t x j b H o w = some q := Path.stable _ _ _ _ _ _ _ a b _ _ _ h hab
    rw [he]

def more : Test (X.answer x j) M where
  reward
    | some (.chosen u K r) =>
        if u = X.answer x j then avg X t x (j+1) k (K ++ [.submitted u]) r D.g else 0
    | _ => 0
  bounds r := by
    have h := (D.bounds ([],[])).1.trans (D.bounds ([],[])).2
    cases r with
    | none => exact ⟨le_rfl,h⟩
    | some r =>
      cases r with
      | pending => exact ⟨le_rfl,h⟩
      | chosen u K r =>
        dsimp only
        split
        · exact avg_bounds X _ _ _ _ _ _ _ D.bounds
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

theorem more_measurable (r : Result ι) :
    Measurable (fun t => (more X t x j D k).reward r) := by
  cases r with
  | none => exact measurable_const
  | some r =>
    cases r with
    | pending => exact measurable_const
    | chosen u K o =>
      by_cases h : u = X.answer x j
      · simp only [more,h,↓reduceIte]
        exact avg_measurable X _ _ _ _ _ _
      · simp only [more,h,↓reduceIte]
        exact measurable_const

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
