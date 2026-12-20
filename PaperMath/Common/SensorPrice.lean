module

public import PaperMath.Common.SensorLedger

/-! The true fee counts every test once. The coordinate accounting is integrable and bounded by s times the true fee, even on failed paths. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}

open MeasureTheory Filter Transcript.Protocol

namespace Experiment.Ledger
variable [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ I A E m} (C : X.Ledger) {s : ℕ} {w γ K : ℝ}

/-- Actual bill, before the allocation to coordinates. -/
def bill (w γ : ℝ) (x : ι → ZMod 2) (z : Sample A E I) : ℝ :=
  γ * (C.paid x z : ℝ) + w * ∑ k, (countAt k (C.reads x z) : ℝ)

theorem bill_eq (w γ : ℝ) (x : ι → ZMod 2) (z : Sample A E I) :
    C.bill w γ x z = γ * (C.paid x z : ℝ) + w * (C.reads x z).length := by
  rw [bill,Observation.Experiment.sum_queries]

theorem bill_le (hw : 0 ≤ w) (γ : ℝ) (x : ι → ZMod 2) (z : Sample A E I) :
    C.bill w γ x z ≤ C.fee w γ x z := by
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hw
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  apply Nat.cast_le.mpr
  apply charge X.cover (fun k => countAt k (C.reads x z))
  intro k _
  obtain ⟨i,hi⟩ := X.marked k
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem fee_le (hw : 0 ≤ w) (hg : 0 ≤ γ) (hs : 1 ≤ s)
    (ha : ∀ k, (X.cover k).card ≤ s) (x : ι → ZMod 2) (z : Sample A E I) :
    C.fee w γ x z ≤ s * C.bill w γ x z := by
  unfold fee bill
  rw [mul_add,mul_left_comm (s:ℝ) w]
  apply add_le_add (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hs))
  apply mul_le_mul_of_nonneg_left _ hw
  rw [← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_mul]
  exact Nat.cast_le.mpr (spread_bounds X.cover (fun k => countAt k (C.reads x z)) X.marked ha).2

theorem budget_of_bill (hw : 0 < w) (hg : 0 < γ) (hs : 1 ≤ s)
    (ha : ∀ k, (X.cover k).card ≤ s)
    (hi : ∀ x, Integrable (C.bill w γ x) X.μ)
    (hb : ∀ x, (∫ z, C.bill w γ x z ∂X.μ) ≤ K) :
    C.Budget w γ (s * K) := by
  intro x
  have hm : Measurable (C.fee w γ x) := by
    unfold fee
    apply Measurable.add
    · exact measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
        (C.measurable_paid x))
    · apply measurable_const.mul
      exact Finset.measurable_sum _ fun i _ =>
        (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (C.measurable_queries x i)
  have hu := C.fee_le hw.le hg.le hs ha x
  have ht := (hi x).const_mul (s:ℝ)
  have hf : Integrable (C.fee w γ x) X.μ := by
    apply ht.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ C.fee w γ x z by unfold fee; positivity)]
      exact hu z
  refine ⟨hf,(integral_mono hf ht hu).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (Nat.cast_nonneg _)

end Experiment.Ledger

end
end PaperMath.Sensors
