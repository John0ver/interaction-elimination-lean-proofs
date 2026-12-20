module

public import PaperMath.Common.StageAverage

/-! Finite-prefix bounds, followed by the limit on the original probability
space. Only traces with all the required submissions correct have nonzero
score. Later failure is included in the pointwise error bound. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

open scoped Topology

abbrev finalCredit (L : ℝ) (x : ι → ZMod 2) (z : Sample A E ι) : ℝ :=
  score L (Fintype.card ι) (X.answer x (m-1))
    (X.P.successTrace (X.M.mulVec x) (X.answer x) (m-1) (observedBits x) z)

theorem credit_integrable {L : ℝ} (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (x : ι → ZMod 2) : Integrable (X.finalCredit L x) X.μ := by
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    intro S _
    exact X.P.measurable_successTrace_test X.measurable (X.M.mulVec x) (X.answer x)
      (m-1) (observedBits x) (fun v => score L (Fintype.card ι) (X.answer x (m-1)) v ∈ S)
  · apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    exact score_abs hL hr _ _

theorem finite_bound {L δ : ℝ} (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hm : (m:ℝ) ≤ Fintype.card ι) (hw : ∀ j, stageWidth X.stage j ≤ 4)
    (hrisk : X.Reliable δ) (k : ℕ) :
    10 * (Fintype.card ι:ℝ) * (∑ x, ∫ z, X.credit L (Fintype.card ι) k z x ∂X.μ) -
      20 * Real.exp (L/2) * ((m:ℝ) * (Fintype.card (ι → ZMod 2) * δ)) ≤
      (1 + (m:ℝ)/32 + 9 * Fintype.card ι) * Fintype.card (ι → ZMod 2) := by
  let μ := X.privateA.prod X.privateE
  have hf (x) := X.P.trace_expectation X.privateA X.privateE X.nonnegative X.le_one
    X.measurable (X.M.mulVec x) (X.answer x) (m-1) k (observedBits x)
    (score L (Fintype.card ι) (X.answer x (m-1))) (score_abs hL hr _)
  have hg (j : Fin m) (x) := X.P.loss_expectation X.privateA X.privateE X.nonnegative X.le_one
    X.measurable (X.M.mulVec x) (X.answer x) j.val k (observedBits x)
  have h := average_sums μ (X.meanCredit L k) (X.errorAt k)
    (fun x => (hf x).1) (fun j x => (hg j x).1) _ _ _ (X.noise_bound hL hr hm hw k)
  have he (x) : (∫ ae, X.meanCredit L k x ae ∂μ) =
      ∫ z, X.credit L (Fintype.card ι) k z x ∂X.μ := (hf x).2
  simp only [he] at h
  have hi (j : Fin m) (x) : (∫ ae, X.errorAt k j x ae ∂μ) ≤ δ :=
    le_trans (X.P.risk_prefix_bound X.privateA X.privateE X.nonnegative X.le_one
      X.measurable (X.M.mulVec x) (X.answer x) (m-1) j.val (by omega) k (observedBits x)) (hrisk x)
  have hu := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun x _ => hi j x
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hu (by positivity))) h

theorem limit_bound {L δ : ℝ} (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hm : (m:ℝ) ≤ Fintype.card ι) (hw : ∀ j, stageWidth X.stage j ≤ 4)
    (hrisk : X.Reliable δ) :
    10 * (Fintype.card ι:ℝ) * (∑ x, ∫ z, X.finalCredit L x z ∂X.μ) -
      20 * Real.exp (L/2) * ((m:ℝ) * (Fintype.card (ι → ZMod 2) * δ)) ≤
      (1 + (m:ℝ)/32 + 9 * Fintype.card ι) * Fintype.card (ι → ZMod 2) := by
  have ht (x) : Tendsto (fun k => ∫ z, X.credit L (Fintype.card ι) k z x ∂X.μ)
      atTop (𝓝 (∫ z, X.finalCredit L x z ∂X.μ)) :=
    X.P.success_integral_limit X.measurable X.μ (X.M.mulVec x) (X.answer x)
      (m-1) (observedBits x) _ (score_zero _ _ _) (score_abs hL hr _)
  have hsum := tendsto_finsetSum Finset.univ (fun x _ => ht x)
  exact le_of_tendsto ((hsum.const_mul (10 * (Fintype.card ι:ℝ))).sub_const _)
    (Eventually.of_forall (X.finite_bound hL hr hm hw hrisk))

end
end PaperMath.Observation.Experiment
