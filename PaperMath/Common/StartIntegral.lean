module

public import PaperMath.Common.StartTest

/-! B.52–B.54, Integration over reached views. Use the tangent to the
negative logarithm directly, so no integrability of log(error) has to
be imposed separately on the set of good views. -/
@[expose] public section
namespace PaperMath.Observation.View
noncomputable section
open MeasureTheory Filter
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {h a e n : Ω → ℝ} {R B δ : ℝ}

def good (h a e : Ω → ℝ) : Set Ω := {v | 1/2 ≤ h v ∧ a v + e v ≤ (1/1024)/2}

theorem measurable_good (hh : Measurable h) (ha : Measurable a) (he : Measurable e) :
    MeasurableSet (good h a e) :=
  (measurableSet_le measurable_const hh).inter (measurableSet_le (ha.add he) measurable_const)

omit [MeasurableSpace Ω] in
theorem views_point (v : Ω) (hh : h v ≤ 4) (ha : 0 ≤ a v) (he : 0 ≤ e v) :
    h v ≤ 1/2 + 4 * (good h a e).indicator (fun _ => (1:ℝ)) v + 8192 * (a v + e v) := by
  by_cases hg : v ∈ good h a e
  · rw [Set.indicator_of_mem hg]
    linarith
  · rw [Set.indicator_of_notMem hg]
    by_cases hl : 1/2 ≤ h v
    · have ht : (1/1024)/2 < a v + e v := lt_of_not_ge fun ht => hg ⟨hl,ht⟩
      linarith
    · linarith

theorem good_mass (hh : Integrable h μ) (ha : Integrable a μ) (he : Integrable e μ)
    (hG : MeasurableSet (good h a e)) (h4 : ∀ᵐ v ∂μ, h v ≤ 4)
    (ha0 : ∀ᵐ v ∂μ, 0 ≤ a v) (he0 : ∀ᵐ v ∂μ, 0 ≤ e v)
    (ht : μ.real Set.univ ≤ R) (hS : (1-δ)*R - 2*B - 2 ≤ ∫ v, h v ∂μ)
    (hA : (∫ v, a v ∂μ) ≤ B) (hE : (∫ v, e v ∂μ) ≤ δ)
    (hR : 16 ≤ R) (hB : B ≤ R / 2^17) (hd : δ ≤ R / 2^17) (hd' : δ ≤ 1/16) :
    R/32 ≤ μ.real (good h a e) := by
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hG
  have hc := integrable_const (μ := μ) ((1:ℝ)/2)
  have hle := integral_mono_ae hh ((hc.add (hi.const_mul 4)).add ((ha.add he).const_mul 8192))
    (by filter_upwards [h4,ha0,he0] with v hv av ev; exact views_point v hv av ev)
  have hm : (∫ v, (good h a e).indicator (fun _ => (1:ℝ)) v ∂μ) = μ.real (good h a e) :=
    integral_indicator_one hG
  simp only [Pi.add_apply] at hle
  have hmi : Integrable (fun v => 1/2 + 4 * (good h a e).indicator (fun _ => (1:ℝ)) v) μ :=
    hc.add (hi.const_mul 4)
  have hmj : Integrable (fun v => 8192 * (a v + e v)) μ := (ha.add he).const_mul 8192
  rw [integral_add hmi hmj] at hle
  rw [integral_add hc (hi.const_mul 4),integral_const,smul_eq_mul,integral_const_mul,hm,
    integral_const_mul,integral_add ha he] at hle
  have hδ := mul_le_mul_of_nonneg_right hd' (show 0 ≤ R by linarith)
  linarith

theorem support_log {M d t : ℝ} (hm : 0 < M) (hd : 0 < d) (ht : 0 < t) :
    Real.log ((1/1024) * M / (2*d)) + 1 - (M/d) * t ≤ Real.log ((1/1024)/(2*t)) := by
  have hh := Real.log_le_sub_one_of_pos (show 0 < (M/d)*t by positivity)
  have h : (1/1024) * M / (2*d) = ((1/1024)/(2*t))*((M/d)*t) := by field_simp
  rw [h, Real.log_mul (by positivity) (by positivity)]
  linarith

theorem appendix_B54 {G : Set Ω} (he : Integrable e μ) (hn : Integrable n μ)
    (hδ : 0 < δ) (hm : 0 < μ.real G)
    (he0 : ∀ᵐ v ∂μ, 0 ≤ e v) (hn0 : ∀ᵐ v ∂μ, 0 ≤ n v)
    (heδ : (∫ v, e v ∂μ) ≤ δ)
    (hlocal : ∀ᵐ v ∂μ.restrict G, 0 < e v ∧
      Real.log ((1/1024) / (2 * e v)) / (32 * Real.log 7) ≤ n v) :
    μ.real G / (32 * Real.log 7) * Real.log ((1/1024) * μ.real G / (2 * δ)) ≤ ∫ v, n v ∂μ := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  let M := μ.real G
  let c := Real.log ((1/1024) * M / (2 * δ))
  have hi := integrable_const (μ := μ.restrict G) (c+1)
  have hv := integral_mono_ae (hi.sub (he.integrableOn.integrable.const_mul (M/δ)))
    (hn.integrableOn.integrable.const_mul (32 * Real.log 7)) (by
      filter_upwards [hlocal] with v hv
      exact (support_log hm hδ hv.1).trans (by
        rw [mul_comm (32 * Real.log 7)]
        exact (div_le_iff₀ (by positivity)).mp hv.2))
  simp only [Pi.sub_apply] at hv
  rw [integral_sub hi (he.integrableOn.integrable.const_mul _),setIntegral_const,smul_eq_mul,
    integral_const_mul,integral_const_mul] at hv
  have ht := (setIntegral_le_integral (s := G) he he0).trans heδ
  have hs := mul_le_mul_of_nonneg_left ht (div_nonneg hm.le hδ.le)
  rw [div_mul_cancel₀ _ hδ.ne'] at hs
  have hu := mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := G) hn hn0)
    (show 0 ≤ 32 * Real.log 7 by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold c M at hv
  linarith only [hv,hs,hu]

end
end PaperMath.Observation.View
