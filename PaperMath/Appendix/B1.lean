module

public import PaperMath.Common.ObservationLedger

/-! Lemma B.1, final PDF pp. 24–25. The bound applies at every world and
on every fixed slice of the independent bit. The same proof also supplies
the observation term of E.6 for a prescribed fixed linear label. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter
open Transcript.Protocol
open scoped Classical
variable {ι ρ κ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E]

theorem log_seventeen_le {R : ℕ} (hR : 16 ≤ R) {δ : ℝ}
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1/δ)) :
    Real.log 17 ≤ Real.log (1/δ) := by
  have h : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  exact (Real.log_le_log (by norm_num) (by linarith)).trans hL

namespace Experiment.Ledger
variable {X : Experiment ι ρ A E m} (C : X.Ledger)
variable {w γ K δ : ℝ}

/-- The actual expected counts are simultaneous certificate weights. For
block j use only the success event through j, before any later feedback. -/
theorem actual_certificate (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (x : ι → ZMod 2) (j : Fin m) :
    IsCertificate 0 (orthogonal (stageKnowledge (rowSpace S) X.stage j.val) :
      Set ({i // (X.stage i).val = j.val} → ZMod 2))
        (fun i => (2 * Real.log 7 / Real.log (1/δ)) * C.meanQueries x i.val) := by
  have hLp : 0 < Real.log (1/δ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hj : j.val ≤ m-1 := by omega
  have hf := C.prefix_integrable hw hg.le hK x j.val hj
  have hc := X.kernel_certificate S hS hδ hL hrisk x j j.val le_rfl hj hf
  have hmono (i : ι) : X.meanCalls x j.val i ≤ C.meanQueries x i :=
    integral_mono_ae (hf i) (C.queries_integrable hw hg.le hK x i) (C.prefix_le x j.val hj i)
  constructor
  · intro i
    exact le_trans (hc.1 i) (mul_le_mul_of_nonneg_left (hmono i.val) (by positivity))
  · intro y hy hne
    exact le_trans (hc.2 y hy hne) (Finset.sum_le_sum
      fun i _ => mul_le_mul_of_nonneg_left (hmono i.val) (by positivity))

theorem actual_observation_lower (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (x : ι → ZMod 2) :
    (w * Real.log (1/δ)) / (2 * Real.log 7) * workflowTker S X.stage ≤
      w * ∑ i, C.meanQueries x i := by
  have hLp : 0 < Real.log (1/δ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hc : workflowTker S X.stage ≤
      (2 * Real.log 7 / Real.log (1/δ)) * ∑ i, C.meanQueries x i := by
    rw [← RetainedAccounting.sum_block_coordinates X.stage (C.meanQueries x), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := tau_le_certificate (C.actual_certificate S hS hw hg hK hδ hL hrisk x j)
    simpa only [certificateMass, ← Finset.mul_sum] using h
  rw [div_mul_eq_mul_div, le_div_iff₀ hLp] at hc
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc hw.le]

theorem fee_with_communication (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (x : ι → ZMod 2) :
    γ * C.meanPaid x + (w * Real.log (1/δ)) / (2 * Real.log 7) * workflowTker S X.stage ≤ K :=
  (add_le_add_right (C.actual_observation_lower S hS hw hg hK hδ hL hrisk x) _).trans
    (C.budget_split hw hg hK x)

/-- B.6 and its consequence in the price window. The two geometric parts
are `Observation.appendix_B7` and `Observation.appendix_B7_sum`. -/
theorem appendix_B1 (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hδ : 0 < δ)
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1/δ)) (hrisk : X.Reliable δ) :
    (w * Real.log (1/δ)) / (2 * Real.log 7) * workflowTker X.M X.stage ≤ K ∧
    (γ / 2 ≤ w * Real.log (1/δ) → γ * workflowTker X.M X.stage / (4 * Real.log 7) ≤ K) := by
  have h := C.fee_with_communication X.M X.full_record_bits hw hg hK hδ
    (log_seventeen_le hR hL) hrisk 0
  have hn : 0 ≤ C.meanPaid 0 := integral_nonneg (fun _ => Nat.cast_nonneg _)
  have hl := (le_add_of_nonneg_left (mul_nonneg hg.le hn)).trans h
  refine ⟨hl,fun hp => le_trans ?_ hl⟩
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  calc
    _ = (γ / 2) / (2 * Real.log 7) * workflowTker X.M X.stage := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by positivity))
      (workflowTker_nonneg _ _)

end Experiment.Ledger
end
end PaperMath.Observation
