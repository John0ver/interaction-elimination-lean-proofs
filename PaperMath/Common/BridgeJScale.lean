module

public import PaperMath.Common.BridgeJIngredients
public import PaperMath.Common.CompletePivot

/-! J.33–J.37 with the same uniform means, the normalized comparison and the sharper strict bound below F. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction Observation 
variable {R t h : ℕ} {ρ : Type*}

namespace Full

theorem ratio_strict : StrictAntiOn (fun x : ℝ => Real.log (x+1)/x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have h1 := Real.log_lt_sub_one_of_pos (show 0 < (y+1)/(x+1) by positivity)
    (ne_of_gt ((one_lt_div (by positivity : 0 < x+1)).mpr (by linarith)))
  rw [Real.log_div (by positivity) (by positivity),lt_sub_iff_add_lt,
    lt_div_iff₀ (by positivity)] at h1
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (x+1)⁻¹ by positivity)
  rw [Real.log_inv,← one_div,le_sub_iff_add_le,le_div_iff₀ (by positivity)] at h2
  rw [div_lt_div_iff₀ hy hx]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ x+1)
  linarith only [mul_lt_mul_of_pos_left h1 hx, mul_le_mul_of_nonneg_right h2
    (sub_nonneg.mpr hxy.le)]

variable {W : Workflow (Fin R) ρ 1} {f : Profile (Fin R)} (P : Model W f)

include P in
theorem appendix_J34_chain (b : Bool) (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w * W.L)
    (hl : W.L ≤ R) :
    let c := (P.C b).uniformPaid
    let n := (P.C b).uniformReads
    let k := worst f / W.γ
    let y := 288*k/R
    1/8 ≤ k ∧ c+1 ≤ 9*k ∧ n ≤ 2*W.L*k ∧ 16*n+1 ≤ (32*W.L+8)*k ∧
      (32*W.L+8)*k ≤ 36*W.L*k ∧ max (Real.log (1/y)) 0 ≤ beta*W.L*y ∧
      pivot W.L ≤ y ∧ W.γ*acquisition R W.L/576 ≤ worst f := by
  intro c n k y
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have hR : 0 < (R:ℝ) := by linarith
  obtain ⟨hc,ht,hfee⟩ := appendix_J2_means P b he
  have hc' := (P.C b).uniformPaid_nonneg
  have hn' := (P.C b).uniformReads_nonneg
  obtain ⟨ha,hb,hd⟩ := appendix_J33 hc' hn' hL W.γpos hp hfee hc
  obtain ⟨hk,hu,hv,h⟩ := appendix_J34 hR hc' hn' hL hl ha (hd.trans (hb.trans ha)) ht
  have hk' : 0 < k := by linarith
  have hn := normalize_J34 hR hk' h
  have hl' : 0 < W.L := by linarith
  refine ⟨hk,hu,hv,by unfold n k; linarith,?_,hn,
    pivot_compare hl' (by unfold y; positivity) hn,?_⟩
  · nlinarith
  have hf := appendix_J36_normalized hR hk' hl' h
  change acquisition R W.L ≤ 576 * (worst f/W.γ) at hf
  rw [← mul_div_assoc,le_div_iff₀ W.γpos] at hf
  linarith only [hf]

include P in
theorem appendix_J37_below (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w * W.L)
    (hl : W.L < fullF R) :
    W.γ*(fullF R + acquisition R W.L)/2^15 <
      W.γ*(fullF R + acquisition R W.L)/(576*49) ∧
    W.γ*(fullF R + acquisition R W.L)/(576*49) ≤ worst f := by
  have hr : 16 ≤ R := by simpa using W.large
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have hlo : 0 < W.L := by linarith
  have hF : 0 < fullF R := hlo.trans hl
  have hA : 0 < acquisition R W.L := by
    have hr₀ : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
    unfold acquisition
    have hh := Real.log_pos (show 1 < W.L+1 by linarith)
    positivity
  have h := (P.view false).appendix_J36 he hp (hl.le.trans (Acquisition.F_le_card _))
  have hc := acquisition_low hr hlo hl.le
  exact ⟨by linarith only [mul_pos W.γpos (add_pos hF hA)],
    by linarith only [h,mul_le_mul_of_nonneg_left hc W.γpos.le]⟩

end Full

end
end PaperMath.Bridge
