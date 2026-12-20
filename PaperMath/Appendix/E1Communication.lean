module

public import PaperMath.Common.LinearLabelCommunication
public import PaperMath.Common.CommunicationAveraging

/-! The communication component E.4--E.5 of Proposition E.1. A fixed public
matrix is encoded by arbitrary variable-length completed binary words. Private
abandonment may depend on the whole world and the private tape. Paid costs may
be extended-valued, so no finite-expectation premise is imposed. This module
does not assert the still separate observation lower bound E.2--E.3/E.6. -/
@[expose] public section
namespace PaperMath.E1Communication
noncomputable section
open MeasureTheory LinearLabelCommunication
open scoped Classical ENNReal
variable {ι κ Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
local instance : DecidableEq (ι → ZMod 2) := Classical.decEq _

def uniformPaid (cost : (ι → ZMod 2) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ x, cost x) / Fintype.card (ι → ZMod 2)

/-- E.4 on an actual fixed tape, now allowing infinite actual paid cost. -/
theorem actual_extended_communication_lower (S : Matrix κ ι (ZMod 2))
    (emit : (ι → ZMod 2) → Option (List Bool))
    (decode : List Bool → (κ → ZMod 2))
    (hdecode : ∀ x word, emit x = some word → decode word = S.mulVec x)
    (hprefix : InformationTheory.IsPrefixFree (completedWords emit : Set (List Bool)))
    (paid : (ι → ZMod 2) → ℝ≥0∞)
    (hpaid : ∀ x word, emit x = some word → (word.length : ℝ≥0∞) ≤ paid x) :
    ENNReal.ofReal (completionMass emit * S.rank +
      completionMass emit * Real.logb 2 (completionMass emit)) ≤ uniformPaid paid := by
  let length : (ι → ZMod 2) → ℕ := fun x => ((emit x).getD []).length
  have hlen : ∀ x word, emit x = some word → word.length ≤ length x := by
    intro x word hx
    simp [length, hx]
  have h := actual_communication_lower S emit decode hdecode hprefix length hlen
  have hn : 0 < (Fintype.card (ι → ZMod 2) : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ENNReal.ofReal ((∑ x, (length x : ℝ)) / Fintype.card (ι → ZMod 2)) :=
      ENNReal.ofReal_le_ofReal h
    _ = (∑ x, (length x : ℝ≥0∞)) / Fintype.card (ι → ZMod 2) := by
      rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
      simp only [ENNReal.ofReal_natCast]
    _ ≤ uniformPaid paid := by
      apply ENNReal.div_le_div_right
      apply Finset.sum_le_sum
      intro x _
      cases he : emit x with
      | none => simp [length, he]
      | some word => simpa only [length, he, Option.getD_some] using hpaid x word he

def completionIndicator (emit : Ω → (ι → ZMod 2) → Option (List Bool))
    (x : ι → ZMod 2) (ω : Ω) : ℝ := if (emit ω x).isSome then 1 else 0

omit [Fintype ι] in
theorem completionIndicator_measurable
    (emit : Ω → (ι → ZMod 2) → Option (List Bool))
    (hm : ∀ x, MeasurableSet {ω | (emit ω x).isSome}) (x : ι → ZMod 2) :
    Measurable (completionIndicator emit x) :=
  Measurable.ite (hm x) measurable_const measurable_const

omit [Fintype ι] [MeasurableSpace Ω] in
theorem completionIndicator_bounds
    (emit : Ω → (ι → ZMod 2) → Option (List Bool)) (x : ι → ZMod 2) (ω : Ω) :
    0 ≤ completionIndicator emit x ω ∧ completionIndicator emit x ω ≤ 1 := by
  unfold completionIndicator
  split_ifs <;> norm_num

theorem completionMass_measurable
    (emit : Ω → (ι → ZMod 2) → Option (List Bool))
    (hm : ∀ x, MeasurableSet {ω | (emit ω x).isSome}) :
    Measurable (fun ω => completionMass (emit ω)) := by
  simp_rw [completionMass_eq]
  exact (Finset.measurable_sum Finset.univ
    (fun x _ => completionIndicator_measurable emit hm x)).div_const _

/-- Independent uniform worlds average the actual per-world completion rates. -/
theorem completionMass_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (emit : Ω → (ι → ZMod 2) → Option (List Bool))
    (hm : ∀ x, MeasurableSet {ω | (emit ω x).isSome}) :
    (∫ ω, completionMass (emit ω) ∂μ) =
      (∑ x, ∫ ω, completionIndicator emit x ω ∂μ) / Fintype.card (ι → ZMod 2) := by
  simp_rw [completionMass_eq]
  rw [integral_div]
  congr 1
  apply integral_finsetSum
  intro x _
  exact CommunicationAveraging.integrable_completion
    (completionIndicator_measurable emit hm x).aestronglyMeasurable
    (Filter.Eventually.of_forall (completionIndicator_bounds emit x))

theorem average_completion_ge (μ : Measure Ω) [IsProbabilityMeasure μ]
    (emit : Ω → (ι → ZMod 2) → Option (List Bool))
    (hm : ∀ x, MeasurableSet {ω | (emit ω x).isSome})
    {δ : ℝ} (hsuccess : ∀ x, 1 - δ ≤ ∫ ω, completionIndicator emit x ω ∂μ) :
    1 - δ ≤ ∫ ω, completionMass (emit ω) ∂μ := by
  rw [completionMass_integral μ emit hm]
  have hn : 0 < (Fintype.card (ι → ZMod 2) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hn).mpr
  calc
    (1 - δ) * Fintype.card (ι → ZMod 2) = ∑ _x : ι → ZMod 2, (1 - δ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun x _ => hsuccess x)

/-- E.5, derived from actual matrix fibers and actual completed prefix words.
No fixed word length, block-diagonal restriction, or prohibition of abandonment
is used. The private-tape space can be infinite and the expected cost can be ∞. -/
theorem appendix_E1_communication_lower
    (S : Matrix κ ι (ZMod 2)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (emit : Ω → (ι → ZMod 2) → Option (List Bool))
    (decode : Ω → List Bool → (κ → ZMod 2))
    (hdecode : ∀ ω x word, emit ω x = some word → decode ω word = S.mulVec x)
    (hprefix : ∀ ω, InformationTheory.IsPrefixFree (completedWords (emit ω) : Set (List Bool)))
    (hm : ∀ x, MeasurableSet {ω | (emit ω x).isSome})
    (paid : Ω → (ι → ZMod 2) → ℝ≥0∞)
    (hpaid : ∀ ω x word, emit ω x = some word → (word.length : ℝ≥0∞) ≤ paid ω x)
    {δ : ℝ} (hδ : δ ≤ 1 / 8)
    (hsuccess : ∀ x, 1 - δ ≤ ∫ ω, completionIndicator emit x ω ∂μ) :
    ENNReal.ofReal ((S.rank : ℝ) / 2) ≤ ∫⁻ ω, uniformPaid (paid ω) ∂μ := by
  apply CommunicationAveraging.half_rank_le_lintegral
    (completionMass_measurable emit hm).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => completionMass_bounds (emit ω))) S.rank
  · exact Filter.Eventually.of_forall (fun ω =>
      actual_extended_communication_lower S (emit ω) (decode ω) (hdecode ω) (hprefix ω)
        (paid ω) (hpaid ω))
  · have h := average_completion_ge μ emit hm hsuccess
    linarith

end
end PaperMath.E1Communication
