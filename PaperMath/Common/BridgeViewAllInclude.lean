module

public import PaperMath.Common.BridgeViewAllLimit

/-! The costs used by the two-root comparison are dominated by the actual full conditional costs, with the same stopping convention. -/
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

variable (d : Quantity) (k : ℕ) {M : ℝ} (T : Family X M)

/-- A statistic supported on a successful submission is bounded by
the same terminal statistic which retains absorbing failures. -/
theorem include_success
    (h : ∀ i y K o, (T i y).reward (some (.chosen (X.answer y i.val) K o)) ≤
      (capped X d k i).g (K,o)) (v : Point A E ι m) :
    effect X T k v ≤ level X d k v := by
  rcases v with ⟨z,i,x⟩
  let q := state X z i x
  have hc : completed q.1 = i.val := state_completed X z i x
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro y
  change fresh X z.1 y i.val k q.1 q.2 (T i y).reward ≤
    avg X z.1 y i.val k q.1 q.2 (capped X d k i).g
  rw [fresh_eq,avg_eq]
  apply integral_mono_of_nonneg (Eventually.of_forall fun w => ((T i y).bounds _).1)
    (stage_int X z.1 y i.val (capped X d k i) k q.1 q.2)
  apply Eventually.of_forall
  intro w
  let r := (X.P.actualTrace z.1.1 (X.M.mulVec y) z.1.2 (X.answer y) i.val k q.1 q.2).evaluate
    (observedBits y) w
  change (T i y).reward r ≤ test i.val _ (stopped X z.1 y i.val k q.1 q.2 w)
  by_cases h0 : ∀ K o, r ≠ some (.chosen (X.answer y i.val) K o)
  · rw [(T i y).support r h0]
    exact (test_bounds _ _ (capped X d k i).bounds _).1
  push Not at h0
  obtain ⟨K,o,he⟩ := h0
  have hs : stopped X z.1 y i.val k q.1 q.2 w = some (K,o) :=
    Path.stops_of_submission _ _ _ _ _ _ _ _ _ _ _ _ he le_rfl hc.le (fun _ => rfl)
  have hh : completed K = i.val :=
    ((trace_shape X z.1 y i i.val k q.1 q.2 hc.le).evaluate
      (observedBits y) w (.chosen _ K o) he).2.1
  rw [he,hs,test,ite_eq_left hh]
  exact h i y K o

theorem debit_level (v : Point A E ι m) :
    localMean X k (debit X) v ≤ level X .paid k v := by
  apply (debit_le X k v).trans
  apply include_success X .paid k (marked X) _ v
  intro i y K o
  simp only [marked,earned,↓reduceIte,capped,expense,qty,both,le_min_iff,le_refl,true_and]
  unfold bitStage
  split <;> linarith [Nat.cast_nonneg (α := ℝ) k]

theorem work_level (v : Point A E ι m) :
    localMean X k (work X) v ≤ level X .queries k v := by
  apply (work_le X k v).trans
  apply include_success X .queries k (recorded X k) _ v
  intro i y K o
  simp only [recorded,earned,↓reduceIte,capped,expense,qty,both]
  exact min_le_min le_rfl (by linarith)

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
