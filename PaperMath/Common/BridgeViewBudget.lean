module

public import PaperMath.Common.BridgeViewMeasure
public import PaperMath.Common.BridgeViewExpenses

/-! B.46. The total entropy of the conditional law on actual views. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy FiniteConditioning
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (hb : ∀ j, stageWidth X.stage j ≤ 4)

local instance (stage : ι → Fin m) (l : Fin m) :
    DecidableEq {i // (stage i).val = l.val} := Classical.decEq _

theorem entropy_measurable :
    Measurable (fun v => (realized X hb v).entropy) := by
  apply measurable_from_prod_countable_left
  rintro ⟨j,x⟩
  apply by_table X j
  intro r
  refine ⟨fun _ => finiteEntropy (conditional prior (tableKey X j r)
    (currentRestriction X.stage j.val) (tableKey X j r x)) / Real.log 2,measurable_const,?_⟩
  intro z hz
  change (slice X z j x (hb j)).entropy = _
  rw [slice_entropy,table_key X j z r hz]

theorem entropy_int :
    Integrable (fun v => (realized X hb v).entropy) (views X) := by
  refine (integrable_const (4:ℝ)).mono' (entropy_measurable X hb).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro v
  have h : 0 ≤ (realized X hb v).entropy := by
    rw [realized,slice_entropy]
    exact div_nonneg (conditional_entropy_nonneg (fun x => (prior_pos x).le) _ _ _)
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [Real.norm_of_nonneg h]
  exact Slice.entropy_le _

variable (C : X.Ledger) {w γ K δ : ℝ}

/-- B.46 averaged over actual reached openings. The loss of entropy is
charged to the original full-run risk and the original paid ledger. -/
theorem entropy_lower (hr : X.Reliable δ) (hw : 0 ≤ w) (hg : 0 < γ)
    (hK : C.Budget w γ K) :
    (1-δ) * Fintype.card ι - 2 * cost X C - 2 ≤
      ∫ v, (realized X hb v).entropy ∂views X := by
  let F := fun v => (realized X hb v).entropy
  have hi := entropy_int X hb
  have hl : Integrable (fun z => (1-loss X z) * (Fintype.card ι:ℝ)) X.μ := ((integrable_const (1:ℝ)).sub (loss_int X)).mul_const (Fintype.card ι:ℝ)
  have hp := (bill_int X C hw hg hK).const_mul 2
  have hp' : Integrable (fun z => (1-loss X z) * Fintype.card ι - 2 * bill X C z) X.μ :=
    hl.sub hp
  have ht : Integrable (fun z => (1-loss X z) * Fintype.card ι - 2 * bill X C z - 2) X.μ :=
    hp'.sub (integrable_const _)
  have he : (∫ z, (1-loss X z) * Fintype.card ι - 2 * bill X C z - 2 ∂X.μ) =
      (1 - ∫ z, loss X z ∂X.μ) * Fintype.card ι - 2 * cost X C - 2 := by
    rw [integral_sub hp' (integrable_const _),integral_sub hl hp,
      integral_mul_const,integral_sub (integrable_const _) (loss_int X),
      integral_const_mul,bill_eq X C hw hg hK]
    simp only [integral_const,probReal_univ,one_smul]
  rw [integral_views X F hi]
  apply le_trans _ (integral_mono_ae ht
    (mix_integrable X F hi) ?_)
  · rw [he]
    gcongr
    exact loss_le X hr
  filter_upwards [bill_le X C] with z hz
  apply le_trans _ (starting_entropy X z hb)
  unfold loss
  linarith only [hz]

end Opening
end ViewTest

end
end PaperMath.Bridge
