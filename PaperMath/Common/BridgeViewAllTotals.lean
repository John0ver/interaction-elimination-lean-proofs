module

public import PaperMath.Common.BridgeViewAllLimit

/-! Formula B.52 for both successful and failed runs. -/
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

variable (C : X.Ledger) {w γ K δ : ℝ}
  (hend : terminates X C) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)

include hend hw hg hK

theorem paid_bound :
    (∫ v, expected X .paid v ∂views X) ≤ cost X C := by
  rw [(full_expectation X .paid C hend hw hg hK).2.2]
  exact (raw_compare X .paid C hend hw hg hK).1

theorem all_queries :
    (∫ v, expected X .queries v ∂views X) = queries X C := by
  rw [(full_expectation X .queries C hend hw hg hK).2.2,
    (raw_compare X .queries C hend hw hg hK).2 rfl]
  apply Finset.sum_congr rfl
  intro x _
  unfold Ledger.meanQueries
  change prior x * (∫ z, ∑ i, (C.queries x z i:ℝ) ∂X.μ) = _
  rw [integral_finsetSum _ fun i _ => C.queries_integrable hw hg.le hK x i]

/-- B.52 on the original experiment, with all observations on failures
and all paid stages retained, including an initial paid discussion. -/
theorem appendix_B52 (hb : ∀ j, stageWidth X.stage j ≤ 4) (hr : X.Reliable δ) :
    (∫ v, expected X .paid v ∂views X) ≤ cost X C ∧
    (∫ v, (realized X hb v).error ∂views X) ≤ δ ∧
    (∫ v, expected X .queries v ∂views X) = queries X C :=
  ⟨paid_bound X C hend hw hg hK,error_bound X hb hr,all_queries X C hend hw hg hK⟩

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
