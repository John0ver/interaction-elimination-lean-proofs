module

public import PaperMath.Common.SensorLedger

/-! E.4–E.6. Average the actual paid word on the same tapes and use the certificate for the local query counts. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}

section
namespace Experiment
open MeasureTheory Filter E1Communication LinearLabelCommunication
open Transcript.Protocol
variable {ι ρ κ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ I A E m} (C : X.Ledger) (S : Matrix κ ι (ZMod 2))

/-- A normally completed initial discussion ends at the first public leaf.
The emitted word counts all paid bits in both directions. The value `none`
denotes private termination without such a leaf. -/
structure InitialEncoding where
  emit : A × E → (ι → ZMod 2) → Option (List Bool)
  decode : A × E → List Bool → (κ → ZMod 2)
  leaf : List Bool → Prop
  firstLeaf : ∀ t x w, emit t x = some w → leaf w ∧ ∀ v, v <+: w → leaf v → v = w
  lossless : ∀ t x w, emit t x = some w → decode t w = S.mulVec x
  normal : ∀ x, MeasurableSet {t | (emit t x).isSome}
  success : ∀ x, ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → (emit z.1 x).isSome
  charged : ∀ x, ∀ᵐ z ∂X.μ, ∀ word, emit z.1 x = some word → word.length ≤ C.paid x z

namespace InitialEncoding
variable {C S} (D : InitialEncoding C S)

abbrev word (z : Sample A E I) := D.emit z.1

theorem measurable_word (x : ι → ZMod 2) :
    MeasurableSet {z | (D.word z x).isSome} :=
  (D.normal x).preimage measurable_fst

theorem prefix_free (t : A × E) :
    InformationTheory.IsPrefixFree (completedWords (D.emit t) : Set (List Bool)) := by
  intro v hv w hw h
  obtain ⟨x,hx⟩ := (mem_completedWords _ v).mp hv
  obtain ⟨y,hy⟩ := (mem_completedWords _ w).mp hw
  exact (D.firstLeaf t y w hy).2 v h (D.firstLeaf t x v hx).1

theorem completion_lower {δ : ℝ} (hrisk : X.Reliable δ) (x : ι → ZMod 2) :
    1 - δ ≤ ∫ z, completionIndicator D.word x z ∂X.μ := by
  let U := {z | (D.word z x).isSome}
  have hsub : ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → z ∈ U := D.success x
  have hmono : X.μ.real (X.G x (m-1)) ≤ X.μ.real U :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have he : (∫ z, completionIndicator D.word x z ∂X.μ) = X.μ.real U := by
    have hi : completionIndicator D.word x = U.indicator (fun _ => (1:ℝ)) := by
      funext z
      by_cases h : z ∈ U
      · rw [Set.indicator_of_mem h]
        exact ite_eq_left h
      · rw [Set.indicator_of_notMem h]
        exact ite_eq_right h
    rw [hi,integral_indicator (D.measurable_word x)]
    simp [U]
  rw [he]
  exact (X.success_mass hrisk x _ le_rfl).trans hmono

end InitialEncoding

namespace Ledger

def uniformCost (z : Sample A E I) : ℝ :=
  (∑ x, (C.paid x z : ℝ)) / Fintype.card (ι → ZMod 2)

variable {w γ K δ : ℝ}

theorem uniformCost_nonneg (z : Sample A E I) : 0 ≤ C.uniformCost z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem uniformCost_integrable (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    Integrable C.uniformCost X.μ :=
  (integrable_finsetSum _ (fun x _ => C.paid_integrable hw.le hg hK x)).div_const _

theorem uniformCost_eq (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    (∫ z, C.uniformCost z ∂X.μ) = (∑ x, C.meanPaid x) / Fintype.card (ι → ZMod 2) := by
  unfold uniformCost meanPaid
  rw [integral_div,integral_finsetSum _ (fun x _ => C.paid_integrable hw.le hg hK x)]

theorem communication_lower (D : InitialEncoding C S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    (S.rank : ℝ) / 2 ≤ (∑ x, C.meanPaid x) / Fintype.card (ι → ZMod 2) := by
  rw [← C.uniformCost_eq hw hg hK]
  apply CommunicationAveraging.half_rank_le_average
    (completionMass_measurable D.word D.measurable_word).aestronglyMeasurable
    (Eventually.of_forall fun z => completionMass_bounds (D.word z))
    (C.uniformCost_integrable hw hg hK) (Eventually.of_forall C.uniformCost_nonneg) S.rank
  · filter_upwards [ae_all_iff.mpr D.charged] with z hz
    exact actual_communication_lower S (D.word z) (D.decode z.1) (D.lossless z.1)
      (D.prefix_free z.1) (fun x => C.paid x z) hz
  · have h := average_completion_ge X.μ D.word D.measurable_word (D.completion_lower hrisk)
    linarith

end Ledger
end Experiment
end

variable [MeasurableSpace A] [MeasurableSpace E]

section
open MeasureTheory Filter LinearStageExecution
namespace Experiment.Ledger
variable {X : Experiment ι ρ I A E m} (C : X.Ledger) (S : Matrix κ ι (ZMod 2))
  {w γ K δ : ℝ}

theorem appendix_E6 (hS : X.LabelBits S) (D : InitialEncoding C S)
    (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hd : 0 < δ)
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1/δ)) (hrisk : X.Reliable δ) :
    γ * ((S.rank : ℝ) / 2) + (w * Real.log (1/δ)) / (2 * Real.log 7) *
      workflowTker S X.stage ≤ K := by
  have h17 := log_seventeen_le hR hL
  have h8 : δ ≤ 1/8 := by linarith [small_risk hd h17]
  exact add_uniform_lower C.meanPaid hg.le (C.communication_lower S D hw hg hK h8 hrisk)
    (C.fee_with_communication S hS hw hg hK hd h17 hrisk)

theorem appendix_E1_lower [Fintype κ] (hrow : rowSpace S ≤ rowSpace X.M)
    (hS : X.LabelBits S) (D : InitialEncoding C S)
    (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hd : 0 < δ) (hprice : γ / 2 ≤ w * Real.log (1/δ))
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1/δ)) (hrisk : X.Reliable δ) :
    γ / 8 * workflowG X.M X.stage ≤ K := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have he : γ / 8 ≤ (w * Real.log (1/δ)) / (2 * Real.log 7) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hprice,mul_lt_mul_of_pos_left BSC.log_seven_lt_two hg]
  calc
    _ ≤ γ / 8 * ((S.rank : ℝ) + workflowTker S X.stage) :=
      mul_le_mul_of_nonneg_left (workflowG_le_rank_residual X.M S X.stage hrow) (by positivity)
    _ ≤ γ * ((S.rank : ℝ) / 2) + (w * Real.log (1/δ)) / (2 * Real.log 7) *
        workflowTker S X.stage := by
      rw [mul_add]
      exact add_le_add (by nlinarith [show (0:ℝ) ≤ (S.rank:ℝ) from Nat.cast_nonneg _])
        (mul_le_mul_of_nonneg_right he (workflowTker_nonneg S X.stage))
    _ ≤ K := C.appendix_E6 S hS D hR hw hg hK hd hL hrisk
end Experiment.Ledger
end

end
end PaperMath.Sensors
