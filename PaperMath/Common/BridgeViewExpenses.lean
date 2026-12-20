module

public import PaperMath.Common.BridgeViewEntropyBits

/-! Average the complete-path failure and the actual paid and observation ledgers over the uniform input. -/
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

variable {δ w γ K : ℝ}

def loss (z : Sample A E ι) := ∑ x, cut prior (full X z) false x

theorem loss_eq : loss X = fun z =>
    ∑ x : Word ι, prior x * ((X.G x (m-1))ᶜ.indicator (1 : Sample A E ι → ℝ) z) := by
  funext z
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : z ∈ X.G x (m-1) <;> simp [cut,full,h]

theorem loss_int : Integrable (loss X) X.μ := by
  rw [loss_eq]
  exact integrable_finsetSum _ fun x _ =>
    ((integrable_const _).indicator (X.measurable_G x _).compl).const_mul _

theorem loss_le (hr : X.Reliable δ) : (∫ z, loss X z ∂X.μ) ≤ δ := by
  rw [loss_eq,integral_finsetSum _ fun x _ =>
    ((integrable_const _).indicator (X.measurable_G x _).compl).const_mul _]
  apply le_trans (b := ∑ x : Word ι, prior x * δ)
  · apply Finset.sum_le_sum
    intro x _
    rw [integral_const_mul,integral_indicator_one (X.measurable_G x _).compl]
    exact mul_le_mul_of_nonneg_left (hr x) (prior_pos x).le
  · rw [← Finset.sum_mul,prior_sum,one_mul]

variable (C : X.Ledger)

def bill (z : Sample A E ι) := ∑ x : Word ι, prior x * C.paid x z

def cost := ∑ x : Word ι, prior x * C.meanPaid x

def queries := ∑ x : Word ι, prior x * ∑ i, C.meanQueries x i

theorem bill_int (hw : 0 ≤ w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    Integrable (bill X C) X.μ :=
  integrable_finsetSum _ fun x _ => (C.paid_integrable hw hg hK x).const_mul _

theorem bill_eq (hw : 0 ≤ w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    (∫ z, bill X C z ∂X.μ) = cost X C := by
  unfold cost bill Ledger.meanPaid
  rw [integral_finsetSum _ fun x _ => (C.paid_integrable hw hg hK x).const_mul _]
  simp only [integral_const_mul]

theorem bill_le : ∀ᵐ z ∂X.μ, (∑ x : Word ι, prior x * (raw X z x).length) ≤ bill X C z := by
  filter_upwards [ae_all_iff.mpr (fun x => word_le X x C)] with z hz
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hz x)) (prior_pos x).le

theorem prices (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    γ * cost X C + w * queries X C ≤ K := by
  unfold cost queries
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply le_trans (b := ∑ x : Word ι, prior x * K)
  · apply Finset.sum_le_sum
    intro x _
    exact (le_of_eq (by ring : γ * (prior x * C.meanPaid x) +
      w * (prior x * ∑ i, C.meanQueries x i) =
      prior x * (γ * C.meanPaid x + w * ∑ i, C.meanQueries x i))).trans
      (mul_le_mul_of_nonneg_left (C.budget_split hw hg hK x) (prior_pos x).le)
  · rw [← Finset.sum_mul,prior_sum,one_mul]

end Opening
end ViewTest

end
end PaperMath.Bridge
