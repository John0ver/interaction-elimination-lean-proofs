module

public import PaperMath.Common.BridgeViewRuns
public import PaperMath.Common.BridgeViewLimit

/-! Posterior averaging for B.49–B.51 over an arbitrary probability space of complete hidden worlds. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem compare_mass {S : Ω → ℝ} {V : Set Ω} {r : ℝ}
    (hS : Integrable S μ) (hs : ∀ᵐ y ∂μ, S y ≤ 1)
    (hm : MeasurableSet V) (hp : 0 < μ.real V)
    (hr : ∀ᵐ y ∂μ, y ∈ V → r ≤ 1 - S y) :
    r ≤ (1 - ∫ y, S y ∂μ) / μ.real V := by
  have h := integral_mono_ae ((integrable_const r).indicator hm)
    ((integrable_const (1:ℝ)).sub hS) (by
      filter_upwards [hr,hs] with y hy hy'
      by_cases h : y ∈ V
      · rw [Set.indicator_of_mem h]; exact hy h
      · rw [Set.indicator_of_notMem h]; exact sub_nonneg.mpr hy')
  simp only [Pi.sub_apply] at h
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,
    integral_sub (integrable_const _) hS,integral_const,probReal_univ,one_smul] at h
  rw [le_div_iff₀ hp,mul_comm]
  exact h

/-- Integrate over the entire posterior. No independence between the
hidden word, the expert tape, and remaining hidden information is needed. -/
theorem average {S F N D : Ω → ℝ} {U V : Set Ω} {a n t : ℝ}
    (hS : Integrable S μ) (hF : Integrable F μ) (hN : Integrable N μ)
    (hs : ∀ᵐ y ∂μ, S y ≤ 1) (hf : ∀ᵐ x ∂μ, F x ≤ 1) (hn : ∀ᵐ x ∂μ, 0 ≤ N x)
    (hu : MeasurableSet U) (hv : MeasurableSet V) (hp : 0 < μ.real V)
    (hpay : (∫ x, S x - F x ∂μ) ≤ a) (hc : (∫ x, N x ∂μ) ≤ n)
    (ht : 0 ≤ t)
    (hle : ∀ᵐ x ∂μ, (1+t) * F x ≤ Real.exp t * D x + Real.log 7 * N x)
    (hpair : ∀ᵐ x ∂μ, x ∈ U → ∀ᵐ y ∂μ, y ∈ V → D x ≤ 1 - S y) :
    (1+t) * (μ.real U - 1 + (∫ x, S x ∂μ) - a) ≤
      μ.real U * Real.exp t / μ.real V * (1 - ∫ x, S x ∂μ) + Real.log 7 * n := by
  let b := Real.exp t * ((1 - ∫ x, S x ∂μ) / μ.real V)
  let I := U.indicator fun _ => (1:ℝ)
  have hi : Integrable I μ := (integrable_const _).indicator hu
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  have htt : 0 ≤ 1+t := by linarith
  have h : ∀ᵐ x ∂μ, (1+t) * (I x - 1 + F x) ≤ b * I x + Real.log 7 * N x := by
    filter_upwards [hf,hn,hle,hpair] with x hx hx' hx'' hx'''
    by_cases h : x ∈ U
    · have hi' : I x = 1 := Set.indicator_of_mem h _
      rw [hi',sub_self,zero_add,mul_one]
      exact hx''.trans (add_le_add
        (mul_le_mul_of_nonneg_left (compare_mass hS hs hv hp (hx''' h)) (Real.exp_pos t).le) le_rfl)
    · have hi' : I x = 0 := Set.indicator_of_notMem h _
      rw [hi',mul_zero,zero_add]
      exact (mul_nonpos_of_nonneg_of_nonpos htt (by linarith)).trans (mul_nonneg h7.le hx')
  have hh := integral_mono_ae (((hi.sub (integrable_const 1)).add hF).const_mul (1+t))
    ((hi.const_mul b).add (hN.const_mul (Real.log 7))) h
  simp only [Pi.sub_apply,Pi.add_apply] at hh
  have hi1 : Integrable (fun x => I x - 1) μ := hi.sub (integrable_const _)
  have hbi : Integrable (fun x => b * I x) μ := hi.const_mul _
  have hln : Integrable (fun x => Real.log 7 * N x) μ := hN.const_mul _
  rw [integral_const_mul,integral_add hi1 hF,
    integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_add hbi hln,integral_const_mul,integral_const_mul] at hh
  have hu' : (∫ x, I x ∂μ) = μ.real U := integral_indicator_one hu
  rw [hu'] at hh
  rw [integral_sub hS hF] at hpay
  have hb : b * μ.real U =
      μ.real U * Real.exp t / μ.real V * (1 - ∫ y, S y ∂μ) := by unfold b; ring
  rw [hb] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hpay htt, mul_le_mul_of_nonneg_left hc h7.le]

end ViewTest

end
end PaperMath.Bridge
