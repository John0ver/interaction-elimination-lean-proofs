module

public import PaperMath.Common.ObservationCertificate

/-! Relating the stopped records to fees on complete sample paths.
The observation ledger includes calls made even on unsuccessful paths. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter
open Transcript.Protocol
open scoped Classical
variable {ι ρ κ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E]

def paidLength {β : Type*} (H : History β) : ℕ :=
  H.countP (fun event => match event with | .paid _ _ => true | .submitted _ => false)

namespace Experiment
variable (X : Experiment ι ρ A E m)

/-- Almost sure records of actual calls and paid symbols. A successful prefix
occurs at the beginning of the same path's observation list, including when
that path fails later. No relation between the costs of different worlds is
imposed. Null sets of divergent paths can be given arbitrary finite counts. -/
structure Ledger where
  reads : (ι → ZMod 2) → Sample A E ι → List (ι × Bool)
  paid : (ι → ZMod 2) → Sample A E ι → ℕ
  measurable_count : ∀ x i, Measurable fun z => countAt i (reads x z)
  measurable_paid : ∀ x, Measurable (paid x)
  records : ∀ x, ∀ᵐ z ∂X.μ, ∀ j, j ≤ m-1 → ∀ n H obs,
    X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) j n z.2 (observedBits x) =
      some (.chosen (X.answer x j) H obs) →
    (obs <+: reads x z) ∧ (j = m-1 → obs = reads x z ∧ paidLength H = paid x z)

namespace Ledger
variable {X} (C : X.Ledger)

def queries (x : ι → ZMod 2) (z : Sample A E ι) (i : ι) : ℕ :=
  countAt i (C.reads x z)

def fee (w γ : ℝ) (x : ι → ZMod 2) (z : Sample A E ι) : ℝ :=
  γ * (C.paid x z : ℝ) + w * ∑ i, (C.queries x z i : ℝ)

def Budget (w γ K : ℝ) : Prop :=
  ∀ x, Integrable (C.fee w γ x) X.μ ∧ (∫ z, C.fee w γ x z ∂X.μ) ≤ K

def meanQueries (x : ι → ZMod 2) (i : ι) : ℝ := ∫ z, (C.queries x z i : ℝ) ∂X.μ

def meanPaid (x : ι → ZMod 2) : ℝ := ∫ z, (C.paid x z : ℝ) ∂X.μ

theorem prefix_le (x : ι → ZMod 2) (j : ℕ) (hj : j ≤ m-1) (i : ι) :
    ∀ᵐ z ∂X.μ, (X.calls x j z i : ℝ) ≤ (C.queries x z i : ℝ) := by
  filter_upwards [C.records x] with z hz
  apply Nat.cast_le.mpr
  by_cases h : z ∈ X.G x j
  · obtain ⟨n,H,obs,he,htrace⟩ := X.P.successTrace_witness _ _ _ _ z h
    obtain ⟨l,hl⟩ := (hz j hj n H obs he).1
    simp [queries, calls, Rules.successCalls, htrace, successReads, ← hl, countAt, tally]
  · unfold G at h
    simp [calls, Rules.successCalls, Rules.successTrace, h, successReads, countAt, tally]

variable {w γ K : ℝ}

theorem queries_integrable (hw : 0 < w) (hg : 0 ≤ γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) (i : ι) : Integrable (fun z => (C.queries x z i : ℝ)) X.μ := by
  refine ((hK x).1.div_const w).mono' ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (C.measurable_count x i)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), le_div_iff₀ hw, mul_comm]
  have h := Finset.single_le_sum (f := fun k => (C.queries x z k : ℝ))
    (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  exact le_trans (mul_le_mul_of_nonneg_left h hw.le)
    (le_add_of_nonneg_left (mul_nonneg hg (Nat.cast_nonneg _)))

theorem paid_integrable (hw : 0 ≤ w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) : Integrable (fun z => (C.paid x z : ℝ)) X.μ := by
  refine ((hK x).1.div_const γ).mono' ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (C.measurable_paid x)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), le_div_iff₀ hg, mul_comm]
  exact le_add_of_nonneg_right (mul_nonneg hw (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))

theorem prefix_integrable (hw : 0 < w) (hg : 0 ≤ γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) (j : ℕ) (hj : j ≤ m-1) : X.FiniteCalls x j := by
  intro i
  refine (C.queries_integrable hw hg hK x i).mono'
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (X.measurable_calls x j i)).aestronglyMeasurable ?_
  filter_upwards [C.prefix_le x j hj i] with z hz
  rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem budget_split (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) :
    γ * C.meanPaid x + w * ∑ i, C.meanQueries x i ≤ K := by
  have h := (hK x).2
  have hp := C.paid_integrable hw.le hg hK x
  have hq := C.queries_integrable hw hg.le hK x
  unfold fee at h
  rw [integral_add (hp.const_mul _) ((integrable_finsetSum _ (fun i _ => hq i)).const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => hq i)] at h
  exact h

end Ledger
end Experiment
end
end PaperMath.Observation
