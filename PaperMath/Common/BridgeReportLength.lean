module

public import PaperMath.Common.BridgeReportClip
public import PaperMath.Common.BridgeReportAverage

/-! H.7. Bound each finite clipped law by the actual ledger expectation using H.6. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {U : Type*} [Fintype U] (S : Statistic A m U)

theorem message_expect (g : U → ℝ) :
    (∑ y, mix X S y * g (message X S y)) =
      ∑ x : Word ι, prior x * ∫ z, g (observe X S x z) ∂X.μ := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he : (∑ t, prob X S t * g (message X S (t,x))) =
      ∫ z, g (observe X S x z) ∂X.μ :=
    (prob_integral X S (fun t => g (message X S (t,x)))).2
  rw [← he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mix,law]
  ring

variable (C : X.Ledger) (hend : terminates X C) {w γ M : ℝ}
  (hw : 0 < w) (hg : 0 < γ) (hM : C.Budget w γ M)
  (K : Archive)

include hend hw hg hM in
theorem short_mean (x : Word ι) :
    (∫ z, ((keep K (diary X x z)).val.length:ℝ) ∂X.μ) ≤
      C.meanPaid x + ∑ i, C.meanQueries x i := by
  have hp := C.paid_integrable hw.le hg hM x
  have hq := fun i => C.queries_integrable hw hg.le hM x i
  have hu := integrable_finsetSum Finset.univ (fun i _ => hq i)
  have he : (∫ z, C.count x z ∂X.μ) = C.meanPaid x + ∑ i, C.meanQueries x i := by
    unfold Ledger.count
    rw [integral_add hp hu,integral_finsetSum _ (fun i _ => hq i)]
    rfl
  have hi := (prob_integral X (clipped A m K)
    (fun t => ((message X (clipped A m K) (t,x)).val.length:ℝ))).1
  rw [← he]
  apply integral_mono_ae hi (hp.add hu)
  filter_upwards [diary_length X x C hend] with z hz
  change ((keep K (diary X x z)).val.length:ℝ) ≤ C.count x z
  rw [← hz]
  exact Nat.cast_le.mpr (keep_le _ _)

include hend hw hg hM in
theorem total_clip :
    totalH X (clipped A m K) ≤ (2 * C.meanCount + 1) * Real.log 2 := by
  apply (shelf_entropy K _ (mix_nn _ _) (mix_sum _ _) (message X (clipped A m K))).trans
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [message_expect X _ (fun u : Shelf K => (u.val.length:ℝ))]
  have ht : C.meanCount = ∑ x : Word ι, prior x * (C.meanPaid x + ∑ i, C.meanQueries x i) := by
    rw [Ledger.meanCount]
    simp only [prior,← Finset.mul_sum]
    rw [one_div,inv_mul_eq_div]
  rw [ht]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (short_mean X C hend hw hg hM K x) (prior_pos x).le

end Report

end
end PaperMath.Bridge
