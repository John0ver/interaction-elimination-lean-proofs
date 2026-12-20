module

public import PaperMath.Common.StartIntegral

/-! Original numerical estimates in B.53 and B.55–B.56. -/
@[expose] public section
namespace PaperMath.Observation.View
noncomputable section
open MeasureTheory Filter
open scoped Classical
variable {R M K B w γ δ : ℝ}

theorem appendix_B53 (hR : 16 ≤ R) (hd : 0 < δ)
    (hL : 8 * Real.log (R+1) ≤ Real.log (1/δ)) :
    δ ≤ 1/(R+1)^8 ∧ δ ≤ 1/16 ∧ δ ≤ R/2^17 := by
  have hr : 0 < R := by linarith
  have h : (R+1)^8 ≤ 1/δ := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    exact hL
  have h' : δ ≤ 1/(R+1)^8 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ hd).mp h
  have h8 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) (show 16 ≤ R+1 by linarith) 8
  have hs := h'.trans (one_div_le_one_div_of_le (by norm_num) h8)
  exact ⟨h',by linarith,by linarith⟩

theorem appendix_B55 (hR : 16 ≤ R) (hd : 0 < δ)
    (hL : 8 * Real.log (R+1) ≤ Real.log (1/δ)) (hm : R/32 ≤ M) :
    R * Real.log (1/δ) / (2048 * Real.log 7) ≤
      R / (1024 * Real.log 7) * Real.log (R / (65536 * δ)) ∧
    R / (1024 * Real.log 7) * Real.log (R / (65536 * δ)) ≤
      M / (32 * Real.log 7) * Real.log ((1/1024)*M / (2*δ)) := by
  have hr : 0 < R := by linarith
  have hm0 : 0 < M := by linarith
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  have hc : Real.log 65536 ≤ 4 * Real.log (R+1) := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) (show 16 ≤ R+1 by linarith) 4
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 65536) (show 65536 ≤ (R+1)^4 by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hl : Real.log (1/δ) / 2 ≤ Real.log (R / (65536 * δ)) := by
    rw [Real.log_div hr.ne' (by positivity),Real.log_mul (by norm_num) hd.ne']
    rw [one_div,Real.log_inv] at hL ⊢
    linarith [Real.log_nonneg (show 1 ≤ R by linarith)]
  have hl0 : 0 ≤ Real.log (R / (65536 * δ)) :=
    le_trans (by linarith [(small_error_B6 hR hd hL).1]) hl
  constructor
  · field_simp
    rw [mul_comm δ 65536]
    linarith only [hl]
  · apply mul_le_mul _ _ hl0 (by positivity)
    · field_simp
      linarith
    · apply Real.log_le_log (by positivity)
      field_simp
      linarith

theorem appendix_B56 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {h a e n : Ω → ℝ} (hh : Integrable h μ) (ha : Integrable a μ)
    (he : Integrable e μ) (hn : Integrable n μ) (hG : MeasurableSet (good h a e))
    (h4 : ∀ᵐ v ∂μ, h v ≤ 4) (ha0 : ∀ᵐ v ∂μ, 0 ≤ a v) (he0 : ∀ᵐ v ∂μ, 0 ≤ e v)
    (hn0 : ∀ᵐ v ∂μ, 0 ≤ n v) (ht : μ.real Set.univ ≤ R)
    (hS : (1-δ)*R - 2*B - 2 ≤ ∫ v, h v ∂μ)
    (hA : (∫ v, a v ∂μ) ≤ B) (hE : (∫ v, e v ∂μ) ≤ δ)
    (hlocal : ∀ᵐ v ∂μ.restrict (good h a e), 0 < e v ∧
      Real.log ((1/1024) / (2 * e v)) / (32 * Real.log 7) ≤ n v)
    (hR : 16 ≤ R) (hd : 0 < δ) (hL : 8 * Real.log (R+1) ≤ Real.log (1/δ))
    (hw : 0 < w) (hg : 0 < γ) (hp : γ/2 ≤ w * Real.log (1/δ))
    (hKB : γ * B ≤ K) (hKN : w * (∫ v, n v ∂μ) ≤ K) :
    γ * R / 2^17 ≤ K := by
  by_cases hB : R/2^17 ≤ B
  · linarith only [hKB,mul_le_mul_of_nonneg_left hB hg.le]
  have hr : 0 < R := by linarith
  obtain ⟨_,hd1,hd2⟩ := appendix_B53 hR hd hL
  have hm := good_mass hh ha he hG h4 ha0 he0 ht hS hA hE hR (le_of_not_ge hB) hd2 hd1
  obtain ⟨h₁,h₂⟩ := appendix_B55 hR hd hL hm
  have hv := h₁.trans (h₂.trans (appendix_B54 he hn hd (lt_of_lt_of_le (by positivity) hm)
    he0 hn0 hE hlocal))
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hu := (mul_le_mul_of_nonneg_left hv hw.le).trans hKN
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
  have hb : γ * R / (4096 * Real.log 7) ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,mul_le_mul_of_nonneg_left hp hr.le]
  exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith [BSC.log_seven_lt_two])) hb

end
end PaperMath.Observation.View
