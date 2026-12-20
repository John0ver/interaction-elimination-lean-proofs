module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! Conditional exponential inequality for the counts in B.3, B.9, B.23
and E.3. The integral on the event is left unnormalised. A supporting line
proves the conditional Jensen step without any independence hypothesis. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem exp_count (n : ℕ) :
    Real.exp (-(Real.log 7) * (n : ℝ)) = (1/7 : ℝ) ^ n := by
  rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num),
    one_div, inv_pow]

theorem exponential_support (a : ℝ) (n : ℕ) :
    a + 1 - Real.log 7 * n ≤ Real.exp a * (1/7 : ℝ) ^ n := by
  rw [← exp_count, ← Real.exp_add]
  exact (le_of_eq (by ring : a + 1 - Real.log 7 * n = a + -Real.log 7 * n + 1)).trans
    (Real.add_one_le_exp _)

theorem count_integrable {N : Ω → ℕ} (hm : Measurable N) :
    Integrable (fun z => (1/7 : ℝ) ^ N z) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact ((measurable_of_countable (fun n : ℕ => (1/7 : ℝ) ^ n)).comp hm).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)

theorem integrated_support {N : Ω → ℕ} (hm : Measurable N) (S : Set Ω)
    (hi : IntegrableOn (fun z => (N z : ℝ)) S μ) (a : ℝ) :
    μ.real S * (a+1) - Real.log 7 * (∫ z in S, (N z : ℝ) ∂μ) ≤
      Real.exp a * (∫ z in S, (1/7 : ℝ) ^ N z ∂μ) := by
  have hc : Integrable (fun _ : Ω => a+1) (μ.restrict S) := integrable_const _
  have hn : Integrable (fun z => Real.log 7 * (N z : ℝ)) (μ.restrict S) :=
    hi.integrable.const_mul _
  have h := integral_mono (hc.sub hn)
    ((count_integrable (μ := μ.restrict S) hm).const_mul (Real.exp a))
    (fun z => exponential_support a (N z))
  simp only [Pi.sub_apply] at h
  rw [integral_sub hc hn, setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul] at h
  exact h

theorem conditional_jensen {N : Ω → ℕ} (hm : Measurable N) (S : Set Ω)
    (hi : IntegrableOn (fun z => (N z : ℝ)) S μ) (hS : 0 < μ.real S) :
    μ.real S * Real.exp (-(Real.log 7) * ((∫ z in S, (N z : ℝ) ∂μ) / μ.real S)) ≤
      ∫ z in S, (1/7 : ℝ) ^ N z ∂μ := by
  let a := Real.log 7 * ((∫ z in S, (N z : ℝ) ∂μ) / μ.real S)
  have h := integrated_support hm S hi a
  have ha : μ.real S * (a + 1) - Real.log 7 * (∫ z in S, (N z : ℝ) ∂μ) = μ.real S := by
    unfold a
    field_simp
    ring
  rw [ha] at h
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos a)).mpr (by rw [mul_comm]; exact h)

/-- The log-likelihood form uses the tangent at log(q/δ). -/
theorem log_count_lower {N : Ω → ℕ} (hm : Measurable N) (S : Set Ω)
    (hi : IntegrableOn (fun z => (N z : ℝ)) S μ) (hS : 0 < μ.real S)
    {δ : ℝ} (hδ : 0 < δ) (h : (∫ z in S, (1/7 : ℝ) ^ N z ∂μ) ≤ δ) :
    μ.real S * Real.log (μ.real S / δ) ≤ Real.log 7 * (∫ z in S, (N z : ℝ) ∂μ) := by
  have h1 := integrated_support hm S hi (Real.log (μ.real S / δ))
  rw [Real.exp_log (div_pos hS hδ)] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left h (div_pos hS hδ).le)
  rw [div_mul_cancel₀ _ hδ.ne'] at h2
  linarith

theorem small_risk {δ : ℝ} (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) :
    δ ≤ 1/17 := by
  have h : (17 : ℝ) ≤ 1/δ := (Real.log_le_log_iff (by norm_num) (by positivity)).mp hL
  rw [le_div_iff₀ hδ] at h
  linarith

theorem confidence_log_bound {δ q : ℝ} (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ))
    (hq : 1-δ ≤ q) :
    Real.log (1/δ) / 2 ≤ q * Real.log (q/δ) := by
  have hδ17 := small_risk hδ hL
  have hq3 : 3/4 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hlog : 3 * Real.log (4/3) ≤ Real.log (1/δ) := by
    apply le_trans _ hL
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, ← Real.log_pow]
    apply Real.log_le_log <;> norm_num
  have hqlog := Real.log_le_log (by norm_num : (0:ℝ) < 3/4) hq3
  rw [show (3:ℝ)/4 = (4/3 : ℝ)⁻¹ by norm_num, Real.log_inv] at hqlog
  have hlarge : Real.log (1/δ) - Real.log (4/3) ≤ Real.log (q/δ) := by
    rw [one_div, Real.log_inv, Real.log_div hq0.ne' hδ.ne']
    linarith
  have hpos : 0 ≤ Real.log (q/δ) := by linarith [Real.log_pos (show (1:ℝ) < 4/3 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hq3 hpos]

end
end PaperMath.Observation
