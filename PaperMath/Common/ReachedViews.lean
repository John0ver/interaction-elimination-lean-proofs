module

public import PaperMath.Common.ObservationJensen

/-! H.14–H.20 at a reached starting view. These estimates also give
the paper's conditional derivation, in addition to the direct argument
on the original ledger used in Proposition H.2. -/
@[expose] public section
namespace PaperMath.Reached
noncomputable section
open MeasureTheory Observation
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem appendix_H14 {e₀ e₁ e : ℝ} (h₀ : 0 ≤ e₀) (h₁ : 0 ≤ e₁)
    (h : e = (e₀+e₁)/2) (hs : e ≤ 1/4) :
    1/2 ≤ 1 - 2*e ∧ 1 - 2*e ≤ 1 - e₀ ∧ e₁ ≤ 2*e := by
  constructor
  · linarith
  · constructor <;> linarith

theorem appendix_H16 {N : Ω → ℕ} (hm : Measurable N) (A : Set Ω)
    (hi : IntegrableOn (fun z => (N z : ℝ)) A μ) {e n : ℝ}
    (hq : 1 - 2*e ≤ μ.real A) (hs : e ≤ 1/4)
    (he : (∫ z in A, (1/7 : ℝ) ^ N z ∂μ) ≤ 2*e)
    (hn : (∫ z in A, (N z : ℝ) ∂μ) ≤ 2*n) :
    0 < e ∧ Real.log (1/(4*e)) / (4 * Real.log 7) ≤ n := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hq' : 0 < μ.real A := by linarith
  have hp := (mul_pos hq' (Real.exp_pos _)).trans_le
    ((conditional_jensen hm A hi hq').trans he)
  have he' : 0 < e := by linarith
  have h := log_count_lower hm A hi hq' hp he
  have h1 : 1 ≤ 1/(4*e) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2 : 1/(4*e) ≤ μ.real A / (2*e) := by
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith
  have hl := mul_le_mul (show (1:ℝ)/2 ≤ μ.real A by linarith)
    (Real.log_le_log (by positivity) h2) (Real.log_nonneg h1) hq'.le
  refine ⟨he',(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [hl,h,mul_le_mul_of_nonneg_left hn h7.le]

theorem appendix_H17 {N : Ω → ℕ} (hm : Measurable N) (A : Set Ω)
    (hi : IntegrableOn (fun z => (N z : ℝ)) A μ) {e n : ℝ}
    (hq : 1 - 2*e ≤ μ.real A) (hnn : 0 ≤ n)
    (he : (∫ z in A, (1/7 : ℝ) ^ N z ∂μ) ≤ 2*e)
    (hn : (∫ z in A, (N z : ℝ) ∂μ) ≤ 2*n) :
    0 < e ∧ max (Real.log (1/(4*e))) 0 / (4 * Real.log 7) ≤ n := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  by_cases hs : e ≤ 1/4
  · obtain ⟨hp,h⟩ := appendix_H16 hm A hi hq hs he hn
    have h1 : 1 ≤ 1/(4*e) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [max_eq_left (Real.log_nonneg h1)]
    exact ⟨hp,h⟩
  · have hp : 0 < e := by linarith
    have h1 : 1/(4*e) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [max_eq_right (Real.log_nonpos (by positivity) h1),zero_div]
    exact ⟨hp,hnn⟩

theorem appendix_H20 (e n : Ω → ℝ) (he : Integrable e μ) (hn : Integrable n μ)
    {δ : ℝ} (hd : 0 < δ) (hp : 0 < μ.real Set.univ)
    (hf : (∫ v, e v ∂μ) ≤ δ)
    (hc : ∀ᵐ v ∂μ, 0 < e v ∧ Real.log (1/(4*e v)) / (4*Real.log 7) ≤ n v) :
    μ.real Set.univ / (4*Real.log 7) * Real.log (μ.real Set.univ/(4*δ)) ≤
      ∫ v, n v ∂μ := by
  let M := μ.real Set.univ
  let a := Real.log (M/(4*δ))
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hM : 0 < M := hp
  have h : (∫ v, (a+1) - (M/δ) * e v ∂μ) ≤ ∫ v, (4*Real.log 7) * n v ∂μ := by
    refine integral_mono_ae ((integrable_const _).sub (he.const_mul _)) (hn.const_mul _) ?_
    filter_upwards [hc] with v hv
    obtain ⟨h0,h1⟩ := hv
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < (M/δ)*e v)
    rw [Real.log_mul (by positivity) h0.ne',Real.log_div hM.ne' hd.ne'] at h2
    rw [one_div,Real.log_inv,Real.log_mul (by norm_num) h0.ne'] at h1
    unfold a
    rw [Real.log_div hM.ne' (by positivity),Real.log_mul (by norm_num) hd.ne']
    linarith
  rw [integral_sub (integrable_const _) (he.const_mul _),integral_const,
    smul_eq_mul,integral_const_mul,integral_const_mul] at h
  have hh := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ M/δ)
  rw [div_mul_cancel₀ _ hd.ne'] at hh
  change M / _ * a ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change M * (a+1) - _ ≤ _ at h
  linarith only [hh,h]

end
end PaperMath.Reached
