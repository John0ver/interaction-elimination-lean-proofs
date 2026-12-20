module

public import PaperMath.Common.ParityReport

/-! I.3. Each unknown parity coordinate must be observed with the
stated expected multiplicity. We count even protocols with unbounded
stopping times via the nonnegative extended integral. -/
@[expose] public section
namespace PaperMath.Observation.ParityTask
noncomputable section
open MeasureTheory Filter Transcript.Protocol
open scoped Classical ENNReal
variable {ι T A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : ParityTask ι T A E) {δ : ℝ}

theorem one_coordinate (hd : 0 < δ) (he : δ ≤ 1/8) (hr : X.reliable δ)
    (x : ι → ZMod 2) (i : ι) (hi : i ∈ X.S) :
    ENNReal.ofReal (Real.log (1/δ)/(2*Real.log 7)) ≤
      ∫⁻ z, (X.paidReads x z i : ℝ≥0∞) ∂X.μ := by
  have hm : Measurable (fun z => (X.paidReads x z i : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (X.measurable_reads x i)
  have hn : 0 ≤ᵐ[X.μ] fun z => (X.paidReads x z i : ℝ) :=
    Eventually.of_forall fun _ => Nat.cast_nonneg _
  simp only [← ENNReal.ofReal_natCast]
  by_cases h : (∫⁻ z, ENNReal.ofReal (X.paidReads x z i : ℝ) ∂X.μ) = ∞
  · exact h.symm ▸ le_top
  have hf := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp h
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn]
  have hq := X.correct_mass hr x
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hj := log_count_lower (X.measurable_reads x i) _ hf.integrableOn (by linarith) hd
    (X.flip hr x i hi)
  obtain ⟨h1,h2⟩ := confidence_eighth hd he hq
  have ht := mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (s := X.correct x) hf hn) h7.le
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1,h2,hj,ht]

theorem successful_reads (hd : 0 < δ) (he : δ ≤ 1/8) (hr : X.reliable δ)
    (x : ι → ZMod 2) :
    ENNReal.ofReal ((X.S.card:ℝ)*Real.log (1/δ)/(2*Real.log 7)) ≤
      ∫⁻ z, ∑ i ∈ X.S, (X.paidReads x z i:ℝ≥0∞) ∂X.μ := by
  rw [lintegral_finsetSum X.S (f := fun i z => (X.paidReads x z i:ℝ≥0∞)) (fun i _ =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp (X.measurable_reads x i))]
  have h := Finset.sum_le_sum (s := X.S) fun i hi => X.one_coordinate hd he hr x i hi
  rw [Finset.sum_const,nsmul_eq_mul] at h
  rw [mul_div_assoc,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact h

theorem appendix_I_parity (hd : 0 < δ) (he : δ ≤ 1/8) (hr : X.reliable δ)
    (x : ι → ZMod 2) (N : Sample A E ι → ℝ≥0∞)
    (hN : ∀ᵐ z ∂X.μ, ∀ n H obs, X.P.finiteTrace z.1.1 (X.record x) z.1.2 (X.target x)
      0 n z.2 (observedBits x) = some (.chosen (X.target x 0) H obs) → (obs.length:ℝ≥0∞) ≤ N z) :
    ENNReal.ofReal ((X.S.card:ℝ)*Real.log (1/δ)/(2*Real.log 7)) ≤
      ∫⁻ z, N z ∂X.μ := by
  apply (X.successful_reads hd he hr x).trans
  apply lintegral_mono_ae
  filter_upwards [hN] with z hz
  by_cases h : z ∈ X.correct x
  · obtain ⟨n,H,obs,ht,htr⟩ := X.P.successTrace_witness _ _ _ _ z h
    apply le_trans _ (hz n H obs ht)
    simp only [paidReads,Rules.successCalls,htr,successReads,← Nat.cast_sum]
    apply Nat.cast_le.mpr
    have hall := tally_eq_sum (fun _ : ι => true) obs
    simp only [Finset.filter_true] at hall
    have htally : tally (fun _ : ι => true) obs = obs.length := by simp [tally]
    rw [htally] at hall
    apply le_trans _ hall.ge
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · unfold correct at h
    simp [paidReads,Rules.successCalls,Rules.successTrace,h,successReads,countAt,tally]

end
end PaperMath.Observation.ParityTask

namespace PaperMath.MajoritySimulation

theorem matched_amplification {q n : ℕ} {δ w γ : ℝ} (hq : 1 ≤ q)
    (hd : 0 < δ) (hw : 0 ≤ w) (hp : w * Real.log (1/δ) ≤ 2*γ)
    (hn : (q * n : ℝ) ≤ 1024 * (q : ℝ) * Real.log ((q : ℝ) / δ)) :
    w * ((q:ℝ)*n) ≤ 1024*q*(w*Real.log q + 2*γ) := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have he : Real.log ((q:ℝ)/δ) = Real.log q + Real.log (1/δ) := by
    rw [Real.log_div hq'.ne' hd.ne',one_div,Real.log_inv,sub_eq_add_neg]
  rw [he] at hn
  linarith only [mul_le_mul_of_nonneg_left hn hw,mul_le_mul_of_nonneg_left hp hq'.le]

end PaperMath.MajoritySimulation
