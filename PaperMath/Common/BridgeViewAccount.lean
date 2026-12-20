module

public import PaperMath.Common.BridgeViewDebit

/-! B.52 for the actual opening distribution. Almost sure finite conditional cost is deduced from the original ledger. -/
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

variable (hb : ∀ j, stageWidth X.stage j ≤ 4)

theorem paid_eq (v : Point A E ι m) :
    (realized X hb v).paid = ⨆ k, localMean X k (debit X) v := by
  unfold Slice.paid
  apply congrArg sSup
  congr 1
  funext k
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  exact (mean_difference _ _ _ _ _).symm

theorem paid_measurable : Measurable (fun v => (realized X hb v).paid) := by
  simp only [paid_eq]
  exact Measurable.iSup fun k => local_measurable X k (debit X)

theorem debit_le (k : ℕ) (v : Point A E ι m) :
    localMean X k (debit X) v ≤ effect X (marked X) k v :=
  local_mono X k (debit X) v fun y =>
    debit_run X v.1.1 y k v.2.1 _ _ (state_completed X v.1 v.2.1 v.2.2)

theorem work_le (k : ℕ) (v : Point A E ι m) :
    localMean X k (work X) v ≤ effect X (recorded X k) k v :=
  local_mono X k (work X) v fun y =>
    work_run X v.1.1 y k v.2.1 _ _ (state_completed X v.1 v.2.1 v.2.2)
      (no_prior X v.2.2 v.2.1 v.1)

theorem pass_cost (F : Payoff ι m) (hn : ∀ j x H r, 0 ≤ F j x H r)
    (hp : ∀ j x H, F j x H (some .pending) = 0)
    {M : ℕ → ℝ} (T : ∀ k, Family X (M k)) (h : ∀ k v, localMean X k F v ≤ effect X (T k) k v)
    {B : ℝ} (hB : ∀ k, amount X (T k) ≤ B) :
    (∀ᵐ v ∂views X, BddAbove (Set.range fun k => localMean X k F v)) ∧
    Integrable (fun v => ⨆ k, localMean X k F v) (views X) ∧
    (∫ v, ⨆ k, localMean X k F v ∂views X) ≤ B := by
  have h0 (k v) : 0 ≤ localMean X k F v :=
    integral_nonneg fun _ => mean_nonneg X.nonnegative X.le_one _ _ _ (hn _ _ _)
  have hi (k) : Integrable (localMean X k F) (views X) := by
    apply (effect_int X (T k) k).mono' (local_measurable X k F).aestronglyMeasurable
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (h0 k v)]
      exact h k v
  apply finite_limit (fun k => localMean X k F) (fun k => local_measurable X k F) hi h0
    (local_increasing X F hn hp)
  intro k
  exact (integral_mono (hi k) (effect_int X (T k) k) (h k)).trans
    ((effect_le X (T k) k).trans (hB k))

variable (C : X.Ledger) {w γ K : ℝ}

theorem paid_total (hend : terminates X C) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    Integrable (fun v => (realized X hb v).paid) (views X) ∧
    (∫ v, (realized X hb v).paid ∂views X) ≤ cost X C := by
  simp only [paid_eq]
  exact (pass_cost X (debit X) (debit_nn X)
    (by intros; simp [debit,correct,free]) (M := fun _ => 1) (fun _ => marked X)
    (debit_le X) (fun _ => marked_cost X C hend hw hg hK)).2

theorem reads_total (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    (∀ᵐ v ∂views X, (realized X hb v).finite) ∧
    Integrable (fun v => (realized X hb v).reads) (views X) ∧
    (∫ v, (realized X hb v).reads ∂views X) ≤ queries X C :=
  pass_cost X (work X) (fun j x H => used_nonneg _ _ _)
    (by intros; rfl) (M := fun k => (k:ℝ)) (recorded X) (work_le X) (recorded_cost X C hw hg hK)

end Opening
end ViewTest

end
end PaperMath.Bridge
