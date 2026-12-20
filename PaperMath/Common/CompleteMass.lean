module

public import PaperMath.Common.CompleteLinear

/-! J.40. Keep the completed mass visible through Jensen and keep the rank-zero case separate. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open scoped Classical
open Transcript.Protocol MeasureTheory Filter E1Communication LinearLabelCommunication
variable {ι ρ κ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E 1} (C : X.Ledger) (S : Matrix κ ι (ZMod 2))
  {w γ K δ : ℝ}

/-- Average payments restricted to normally completed initial words.
Payments on abandoned paths are discarded in this lower bound. -/
def normalCost (D : InitialEncoding C S) (z : Sample A E ι) : ℝ :=
  (∑ x, if (D.word z x).isSome then (C.paid x z:ℝ) else 0) / Fintype.card (ι → ZMod 2)

variable (D : InitialEncoding C S)

theorem normal_bounds (z : Sample A E ι) :
    0 ≤ C.normalCost S D z ∧ C.normalCost S D z ≤ C.uniformCost z := by
  unfold normalCost uniformCost
  constructor
  · apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg (fun _ _ => by split <;> simp)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum (fun _ _ => by split <;> simp)

theorem normal_integrable (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    Integrable (C.normalCost S D) X.μ := by
  unfold normalCost
  apply Integrable.div_const
  apply integrable_finsetSum
  intro x _
  apply ((C.paid_integrable hw.le hg hK x).indicator (D.measurable_word x)).congr
  filter_upwards with z
  simp [Set.indicator]

/-- Kraft and the rank bound for each fixed pair of tapes give the
pointwise inequality, including the case of no completed leaves. -/
theorem normal_pointwise :
    ∀ᵐ z ∂X.μ, completionMass (D.word z) * S.rank +
      completionMass (D.word z) * Real.logb 2 (completionMass (D.word z)) ≤
      C.normalCost S D z := by
  filter_upwards [ae_all_iff.mpr D.charged] with z hz
  let cost := fun x => if (D.word z x).isSome then C.paid x z else 0
  have hc : ∀ x v, D.word z x = some v → v.length ≤ cost x := by
    intro x v hv
    simpa only [cost,hv,Option.isSome_some,ite_true] using hz x v hv
  simpa only [normalCost,completionMass,cost,apply_ite Nat.cast,Nat.cast_zero] using
    actual_communication_lower S (D.word z) (D.decode z.1) (D.lossless z.1)
      (D.prefix_free z.1) cost hc

theorem appendix_J40_mass (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (he : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    let g := ∫ z, completionMass (D.word z) ∂X.μ
    let c := ∫ z, C.normalCost S D z ∂X.μ
    1-δ ≤ g ∧ 7/8 ≤ g ∧
      g * (S.rank + Real.logb 2 g) ≤ c ∧
      (1 ≤ S.rank → (S.rank:ℝ)/2 ≤ g * (S.rank + Real.logb 2 g)) ∧
      (S.rank:ℝ)/2 ≤ c ∧ c ≤ C.uniformPaid := by
  intro g c
  have h₁ : 1-δ ≤ g := average_completion_ge X.μ D.word D.measurable_word (D.completion_lower hrisk)
  have h₂ : 7/8 ≤ g := by linarith
  have hi := C.normal_integrable S D hw hg hK
  have h₃ : g * (S.rank + Real.logb 2 g) ≤ c := by
    rw [mul_add]
    exact CommunicationAveraging.completed_communication_average
      (completionMass_measurable D.word D.measurable_word).aestronglyMeasurable
      (Eventually.of_forall fun z => completionMass_bounds (D.word z)) hi S.rank
      (C.normal_pointwise S D)
  have h₄ : 1 ≤ S.rank → (S.rank:ℝ)/2 ≤ g * (S.rank + Real.logb 2 g) := by
    intro h
    have hb : (1:ℝ) ≤ S.rank := by exact_mod_cast h
    have hlog := CommunicationAveraging.logb_completion_lower h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ (S.rank:ℝ)-1/4 by linarith),
      mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ g)]
  refine ⟨h₁,h₂,h₃,h₄,?_,?_⟩
  · by_cases hr : 1 ≤ S.rank
    · exact (h₄ hr).trans h₃
    rw [show S.rank = 0 by omega,Nat.cast_zero,zero_div]
    exact integral_nonneg fun z => (C.normal_bounds S D z).1
  · exact (integral_mono hi (C.uniformCost_integrable hw hg hK)
      (fun z => (C.normal_bounds S D z).2)).trans_eq (C.uniformCost_eq hw hg hK)

end
end PaperMath.Observation.Experiment.Ledger
