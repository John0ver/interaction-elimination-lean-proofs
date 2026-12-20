module

public import PaperMath.Common.GraphConverse

/-! L.41–L.45. Both constraints on paid advice and observations use the same uniform prior. Rescaling by the actual worst fee gives the factor 576, including the endpoint L = r. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees Observation Complete JIsolation
variable {W : Workflow (Fin r) (Fin n) 1} {f : Profile (Fin r)} {b : Bool}
    {ℓ y k R : ℝ}

theorem averaged_counts (Z : W.Presentation f b) (he : W.δ ≤ 1/8) :
    (r:ℝ)/4 ≤ Z.C.uniformPaid + Z.C.uniformReads ∧
    Advice.target r Z.C.uniformPaid ≤ 16*Z.C.uniformReads+1 ∧
    W.γ*Z.C.uniformPaid + W.w*Z.C.uniformReads ≤ worst f := by
  have hc := (Z.acquisition he).1
  rw [Fintype.card_fin,Experiment.Ledger.meanCount,Finset.sum_add_distrib,add_div] at hc
  obtain ⟨ht,hf⟩ := Z.advice he
  rw [Fintype.card_fin] at ht
  exact ⟨hc,ht,hf⟩

theorem rescale_counts (hr : 0 < R) (hk : 0 < k)
    (ha : R/Real.log 7 * max (Real.log (R/(288*k))) 0 ≤ 36*ℓ*k) :
    max (Real.log (1/(288*k/R))) 0 ≤ Real.log 7/8 * ℓ * (288*k/R) := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  rw [div_mul_eq_mul_div,div_le_iff₀ h7] at ha
  rw [show 1/(288*k/R) = R/(288*k) by field_simp]
  apply le_of_mul_le_mul_left _ hr
  apply ha.trans_eq
  field_simp
  ring

theorem price_ratio (Z : W.Presentation f b) (he : W.δ ≤ 1/8)
    (hp : W.γ/2 ≤ W.w*W.L) (hl : W.L ≤ r) :
    let k := worst f/W.γ
    let y := 288*k/r
    (Z.C.uniformPaid+Z.C.uniformReads)/(2*W.L) ≤ k ∧
    (r:ℝ)/(8*W.L) ≤ (Z.C.uniformPaid+Z.C.uniformReads)/(2*W.L) ∧
    1/8 ≤ k ∧ Z.C.uniformPaid ≤ k ∧ Z.C.uniformReads ≤ 2*W.L*k ∧
    Z.C.uniformPaid+1 ≤ 9*k ∧ 16*Z.C.uniformReads+1 ≤ 36*W.L*k ∧
    max (Real.log (1/y)) 0 ≤ Real.log 7/8 * W.L * y := by
  intro k y
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have hR : 0 < (r:ℝ) := by linarith
  have hc := Z.C.uniformPaid_nonneg
  have hn := Z.C.uniformReads_nonneg
  obtain ⟨hs,ht,hf⟩ := averaged_counts Z he
  obtain ⟨ha,hb,hd⟩ := appendix_J33 hc hn hL W.γpos hp hf hs
  obtain ⟨hk,hu,hv,hw⟩ := appendix_J34 hR hc hn hL hl ha (hd.trans (hb.trans ha)) ht
  have hl0 : 0 < W.L := by linarith
  have hm : 0 ≤ Z.C.uniformReads/(2*W.L) := by positivity
  refine ⟨hb.trans ha,hd,hk,(le_add_of_nonneg_right hm).trans ha,hv,hu,?_,
    rescale_counts hR (by linarith : 0 < worst f / W.γ) hw⟩
  unfold k
  nlinarith only [hv,hk,hL]

theorem ratio_obstruction (hL : 2 ≤ ℓ) (hy : 0 < y)
    (hs : y < Real.log (ℓ+1)/(2*ℓ)) :
    Real.log 7/8 * ℓ * y < Real.log (ℓ+1)/2 ∧
    Real.log (ℓ+1)/2 ≤ Real.log (2*ℓ/Real.log (ℓ+1)) ∧
    Real.log (2*ℓ/Real.log (ℓ+1)) < Real.log (1/y) := by
  have hl : 0 < ℓ := by linarith
  have hlog := Real.log_pos (show 1 < ℓ+1 by linarith)
  rw [lt_div_iff₀ (by positivity)] at hs
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,mul_lt_mul_of_pos_right BSC.log_seven_lt_two (mul_pos hl hy),
      mul_pos hl hy]
  · rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ hlog]
    have hu := (appendix_J35 hL).2
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
    linarith
  · apply Real.log_lt_log (by positivity)
    rw [div_lt_div_iff₀ hlog hy]
    linarith

theorem acquisition_price (Z : W.Presentation f b) (he : W.δ ≤ 1/8)
    (hp : W.γ/2 ≤ W.w*W.L) (hl : W.L ≤ r) :
    W.γ * acquisition r W.L / 576 ≤ worst f := by
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have hR : 0 < (r:ℝ) := by linarith
  have hl0 : 0 < W.L := by linarith
  obtain ⟨_,_,hk,_,_,_,_,ha⟩ := price_ratio Z he hp hl
  have hk0 : 0 < worst f / W.γ := by linarith
  have hs : Real.log (W.L+1)/(2*W.L) ≤ 288*(worst f/W.γ)/r := by
    by_contra! lt
    obtain ⟨hu,hv,hw⟩ := ratio_obstruction hL (by positivity) lt
    exact (not_lt_of_ge ha) (lt_of_lt_of_le (hu.trans (hv.trans_lt hw)) (le_max_left _ _))
  rw [div_le_div_iff₀ (by positivity) hR] at hs
  unfold acquisition
  have hγ := W.γpos
  field_simp at hs ⊢
  linarith

end
end PaperMath.Graph
