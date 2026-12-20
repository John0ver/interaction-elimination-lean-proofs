module

public import PaperMath.Common.AdviceFee
public import PaperMath.Common.LowPrice

/-! Equations J.33–J.36. Counts are unconditional averages for the
same prior. No lower bound on the geometric confidence is used. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open Advice JIsolation
variable {r c n L k w γ K : ℝ}

theorem appendix_J33 (hc : 0 ≤ c) (hn : 0 ≤ n) (hL : 2 ≤ L) (hg : 0 < γ)
    (hp : γ/2 ≤ w*L) (hfee : γ*c + w*n ≤ K) (hcount : r/4 ≤ c+n) :
    c + n/(2*L) ≤ K/γ ∧ (c+n)/(2*L) ≤ c+n/(2*L) ∧ r/(8*L) ≤ (c+n)/(2*L) := by
  have hl : 0 < L := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ hg]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hp hn,mul_le_mul_of_nonneg_left hfee hl.le]
  · field_simp
    nlinarith
  · field_simp
    linarith

theorem appendix_J34 (hr : 0 < r) (hc : 0 ≤ c) (hn : 0 ≤ n) (hL : 2 ≤ L)
    (hLr : L ≤ r) (h1 : c + n/(2*L) ≤ k) (h2 : r/(8*L) ≤ k)
    (ht : target r c ≤ 16*n+1) :
    1/8 ≤ k ∧ c+1 ≤ 9*k ∧ n ≤ 2*L*k ∧
    r/Real.log 7 * max (Real.log (r/(288*k))) 0 ≤ 36*L*k := by
  have hl : 0 < L := by linarith
  have hk : 1/8 ≤ k := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) h2
  have hk0 : 0 < k := by linarith
  have hb : c+1 ≤ 9*k := by linarith [show 0 ≤ n/(2*L) by positivity]
  have hh : n ≤ 2*L*k := by
    have h : n/(2*L) ≤ k := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨hk,hb,hh,?_⟩
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hlog := Real.log_le_log (by positivity : 0 < r/(288*k))
    (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith : 32*(c+1) ≤ 288*k))
  apply (mul_le_mul_of_nonneg_left (max_le_max hlog le_rfl) (by positivity :
    0 ≤ r/Real.log 7)).trans
  exact ht.trans (by nlinarith)

theorem appendix_J35 (hL : 2 ≤ L) :
    Real.log (L+1) * Real.sqrt (L+1) ≤ 2*L ∧
    Real.log (L+1)/(2*L) * Real.exp (Real.log (L+1)/2) ≤ 1 := by
  have hl : 0 < L := by linarith
  have hz := Real.sqrt_pos.mpr (show 0 < L+1 by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ L+1 by positivity)
  have hh := Real.log_le_sub_one_of_pos hz
  rw [Real.log_sqrt (by positivity)] at hh
  have h : Real.log (L+1) * Real.sqrt (L+1) ≤ 2*L := by
    nlinarith [mul_le_mul_of_nonneg_right hh hz.le]
  refine ⟨h,?_⟩
  rw [← Real.log_sqrt (by positivity),Real.exp_log hz,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact h

theorem force_acquisition (hr : 0 < r) (hk : 0 < k) (hL : 2 ≤ L)
    (ha : r/Real.log 7 * max (Real.log (r/(288*k))) 0 ≤ 36*L*k) :
    r * Real.log (L+1) / L ≤ 576*k := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hl : 0 < L := by linarith
  have hlog := Real.log_pos (show (1:ℝ)<L+1 by linarith)
  by_contra! h
  rw [lt_div_iff₀ hl] at h
  have h1 : 288*k/r < Real.log (L+1)/(2*L) := by
    rw [div_lt_div_iff₀ hr (by positivity)]
    linarith
  have h2 := (mul_lt_mul_of_pos_right h1 (Real.exp_pos (Real.log (L+1)/2))).trans_le (appendix_J35 hL).2
  have h3 : Real.log (L+1)/2 < Real.log (r/(288*k)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity),lt_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr] at h2
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ h7] at ha
  have h4 := mul_lt_mul_of_pos_left (h3.trans_le (le_max_left _ 0)) hr
  linarith only [ha,h4,h,mul_pos hl hk,mul_lt_mul_of_pos_left BSC.log_seven_lt_two (mul_pos hl hk)]

end
end PaperMath.Complete

namespace PaperMath.Fees.Workflow.Presentation
noncomputable section
open Complete JIsolation Observation
variable {R : ℕ} {ρ : Type*} {W : Workflow (Fin R) ρ 1}
    {f : Profile (Fin R)} {b : Bool} (Z : W.Presentation f b)

include Z

theorem appendix_J36 (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w * W.L) (hr : W.L ≤ R) :
    W.γ * JIsolation.acquisition R W.L / 576 ≤ worst f := by
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have hR : 0 < (R:ℝ) := by linarith
  have hc := (Z.acquisition he).1
  rw [Fintype.card_fin,Experiment.Ledger.meanCount,Finset.sum_add_distrib,add_div] at hc
  obtain ⟨ht,hfee⟩ := Z.advice he
  rw [Fintype.card_fin] at ht
  obtain ⟨ha,hb,hd⟩ := appendix_J33 Z.C.uniformPaid_nonneg Z.C.uniformReads_nonneg hL
    W.γpos hp hfee hc
  obtain ⟨hk,_,_,h⟩ := appendix_J34 hR Z.C.uniformPaid_nonneg Z.C.uniformReads_nonneg
    hL hr ha (hd.trans (hb.trans ha)) ht
  have H := force_acquisition hR (by linarith : 0 < worst f / W.γ) hL h
  rw [← mul_div_assoc,le_div_iff₀ W.γpos] at H
  unfold JIsolation.acquisition
  linarith only [H]

end
end PaperMath.Fees.Workflow.Presentation
