module

public import PaperMath.Common.BridgeClasses

/-! Definition 2.1 and equation (2.1) including infinite expected fees. The supremum is over all worlds and both private bits. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees MeasureTheory


open scoped ENNReal
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

/-- The hypotheses of Definition 2.1, before restricting the fee. -/
structure Admissible (W : Workflow ι ρ m) where
  A : Type
  E : Type
  [spaceA : MeasurableSpace A]
  [spaceE : MeasurableSpace E]
  X : Bool → Experiment ι ρ A E m
  matrix : ∀ b, (X b).M = W.M
  stage : ∀ b, (X b).stage = W.stage
  noise : ∀ b, (X b).p = W.p
  bit : ∀ b, (X b).u = b
  parser : ∀ b, (X b).P.parser = (X false).P.parser
  allowed : ∀ b, (X b).P.allowed = (X false).P.allowed
  expert : ∀ b, (X b).P.expertBit = (X false).P.expertBit
  abandonment : ∀ b, (X b).P.expertAbandons = (X false).P.expertAbandons
  tapeA : ∀ b, (X b).privateA = (X false).privateA
  tapeE : ∀ b, (X b).privateE = (X false).privateE
  reliable : ∀ b, (X b).Reliable W.δ
  C : ∀ b, (X b).Ledger
  ends : ∀ b x, ∀ᵐ z ∂(X b).μ, ∃ H, endpoint (C b) x z H

attribute [instance] Admissible.spaceA Admissible.spaceE

namespace Admissible
variable (P : Admissible W)

def initialAt (leaf : List Bool → Prop) : Prop :=
  ∀ b a H r, AtLeaf (leaf (paidWord H)) ((P.X b).P.agent a H r)

def initial : Prop := ∃ leaf, P.initialAt leaf

structure Linear (P : Admissible W) where
  index : Type
  [finite : Fintype index]
  S : Matrix index ι (ZMod 2)
  legal : rowSpace S ≤ rowSpace W.M
  labels : ∀ b, (P.X b).LabelBits S
  code : ∀ b, Experiment.InitialEncoding (P.C b) S
  phase : ∀ b, P.initialAt (code b).leaf
  emitted : ∀ b x, ∀ᵐ z ∂(P.X b).μ, ∃ H, endpoint (P.C b) x z H ∧
    (code b).emit z.1 x = if (code b).leaf (paidWord H) then some (paidWord H) else none

def expected (x : ι → ZMod 2) (b : Bool) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((P.C b).fee W.w W.γ x z) ∂(P.X b).μ

def value : ℝ≥0∞ := ⨆ x, ⨆ b, P.expected x b

def profile : Profile ι := fun x b => ∫ z, (P.C b).fee W.w W.γ x z ∂(P.X b).μ

theorem expected_le (x : ι → ZMod 2) (b : Bool) : P.expected x b ≤ P.value :=
  le_iSup_of_le x (le_iSup_of_le b le_rfl)

theorem nonneg (x : ι → ZMod 2) (b : Bool) (z : Sample P.A P.E ι) :
    0 ≤ (P.C b).fee W.w W.γ x z := by
  unfold Experiment.Ledger.fee
  exact add_nonneg (mul_nonneg W.γpos.le (Nat.cast_nonneg _))
    (mul_nonneg W.wpos.le (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))

theorem measurable (x : ι → ZMod 2) (b : Bool) :
    Measurable ((P.C b).fee W.w W.γ x) := by
  unfold Experiment.Ledger.fee
  refine (measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp ((P.C b).measurable_paid x))).add
    (measurable_const.mul ?_)
  exact Finset.measurable_fun_sum _ (fun i _ => (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp ((P.C b).measurable_count x i))

theorem integrable (h : P.value ≠ ∞) (b : Bool) (x : ι → ZMod 2) :
    Integrable ((P.C b).fee W.w W.γ x) (P.X b).μ := by
  refine ⟨(P.measurable x b).aestronglyMeasurable,?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (P.nonneg x b))).mpr
    ((P.expected_le x b).trans_lt (lt_top_iff_ne_top.mpr h))

theorem profile_nonneg (x : ι → ZMod 2) (b : Bool) : 0 ≤ P.profile x b :=
  integral_nonneg (P.nonneg x b)

theorem expected_ofReal (h : P.value ≠ ∞) (x : ι → ZMod 2) (b : Bool) :
    ENNReal.ofReal (P.profile x b) = P.expected x b :=
  ofReal_integral_eq_lintegral_ofReal (P.integrable h b x)
    (Filter.Eventually.of_forall (P.nonneg x b))

theorem value_ofReal (h : P.value ≠ ∞) :
    P.value = ENNReal.ofReal (worst P.profile) := by
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun b => ?_
    rw [← P.expected_ofReal h]
    exact ENNReal.ofReal_le_ofReal (le_worst _ x b)
  · refine (ENNReal.ofReal_le_iff_le_toReal h).mpr ((worst_le _).mpr ?_)
    intro x b
    rw [← ENNReal.ofReal_le_iff_le_toReal h,P.expected_ofReal h]
    exact P.expected_le x b

end Admissible

end
end PaperMath.Bridge
