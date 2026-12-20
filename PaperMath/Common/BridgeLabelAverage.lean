module

public import PaperMath.Common.BridgeLabelLength

/-! E.5. Convexity, the completed mass and the average paid length for a matrix of any rank. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment E1Communication LinearLabelCommunication CommunicationAveraging


namespace EqualLabels

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {κ : Type*} {S : Matrix κ ι (ZMod 2)} (C : X.Ledger)
  (D : InitialEncoding C S) {w γ K δ : ℝ}

/-- Completion probability averaged over just the two private variables. -/
theorem mean_completion (hr : X.Reliable δ) :
    1-δ ≤ ∫ t, completionMass (D.emit t) ∂tapes X := by
  let g := fun t => completionMass (D.emit t)
  have hi : Integrable (fun z => g z.1) ((tapes X).prod X.noise) :=
    integrable_completion (completionMass_measurable D.word D.measurable_word).aestronglyMeasurable
      (Eventually.of_forall fun z => completionMass_bounds (D.word z))
  have h : 1-δ ≤ ∫ z, g z.1 ∂(tapes X).prod X.noise :=
    average_completion_ge X.μ D.word D.measurable_word (D.completion_lower hr)
  rw [integral_prod _ hi] at h
  simpa [g] using h

theorem positive_rank {b : ℕ} (hb : 1 ≤ b) {g : ℝ} (hg : 7/8 ≤ g) :
    (b:ℝ)/2 ≤ 7/8 * ((b:ℝ) - 1/4) ∧
    7/8 * ((b:ℝ) - 1/4) ≤ g * b + g * Real.logb 2 g := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 ≤ g := by linarith
  have hl := mul_le_mul_of_nonneg_left (logb_completion_lower hg) hp
  have hm := mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ (b:ℝ)-1/4)
  constructor <;> linarith

/-- E.5 with the original average completion rate and the full maximum,
including the branch where the label matrix has rank zero. -/
theorem appendix_E5 (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : δ ≤ 1/8) (hr : X.Reliable δ) :
    let g := ∫ t, completionMass (D.emit t) ∂tapes X
    1-δ ≤ g ∧ (S.rank:ℝ)/2 ≤ max 0 (g*S.rank + g*Real.logb 2 g) ∧
    max 0 (g*S.rank + g*Real.logb 2 g) ≤
      (∑ x, C.meanPaid x) / Fintype.card (ι → ZMod 2) := by
  intro g
  have hb : 1-δ ≤ g := mean_completion X C D hr
  refine ⟨hb,half_rank_le_completed (by linarith) _,?_⟩
  rw [← average_cost X C hw hg hK]
  refine max_le (integral_nonneg fun t => integral_nonneg (fun v => C.uniformCost_nonneg (t,v))) ?_
  apply completed_communication_average
    (completionMass_measurable D.emit D.normal).aestronglyMeasurable
    (Eventually.of_forall fun t => completionMass_bounds (D.emit t))
    (cost_integrable X C hw hg hK)
  filter_upwards [appendix_E4 X C D hw hg hK] with t h
  exact h.1.trans h.2

end EqualLabels

end
end PaperMath.Bridge
