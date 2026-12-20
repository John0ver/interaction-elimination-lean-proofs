module

public import PaperMath.Common.BridgeGraphLower
public import PaperMath.Appendix.LThreshold

/-! After L.8. The sufficient and necessary conditions at the actual infima allow an arbitrary fixed scaling of confidence. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph JIsolation
variable {n r g : ℕ} {W : Workflow (Fin r) (Fin n) 1} {ℓ c : ℝ}

theorem constant_threshold (hr : 1 ≤ r) (hl : 0 < ℓ)
    (hc : 1 ≤ c) (hb : geoThreshold r ≤ c*ℓ) :
    acquisition r ℓ ≤ 2*c*unitCost r := by
  rcases le_total (geoThreshold r) ℓ with ht|ht
  · have hx := mul_le_mul_of_nonneg_right hc (zero_le_one.trans (unit_one hr))
    linarith only [threshold_suffices hr ht,hx]
  have ha : (0:ℝ) < BCH.ell r := Nat.cast_pos.mpr (BCH.ell_pos hr)
  have hu : ℓ + 1 ≤ ((BCH.ell r:ℝ)+1)^2 := by
    have hy := Real.log_le_sub_one_of_pos (show 0 < (BCH.ell r:ℝ)+1 by positivity)
    unfold geoThreshold at ht
    nlinarith
  have hlog := Real.log_le_log (show 0 < ℓ+1 by positivity) hu
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  have hx : (BCH.ell r:ℝ)*Real.log (ℓ+1) ≤ 2*c*ℓ := by
    unfold geoThreshold at hb
    linarith only [hb,mul_le_mul_of_nonneg_left hlog ha.le]
  rw [acquisition,unitCost,← mul_div_assoc,div_le_div_iff₀ hl ha]
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) r)]

theorem geometric_infimum (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (hc : 1 ≤ c) (hl : geoThreshold r ≤ c * W.L) :
    let S := classes W
    W.γ * unitCost r / 23360 ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      S.lin ≤ 2^52 * c * W.γ * unitCost r := by
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have ht := constant_threshold h.pos (by linarith : 0 < W.L) hc hl
  obtain ⟨h1,h2⟩ := unit_compare h.pos
  obtain ⟨hlb,ha,hb,hub⟩ := cost_L46 h he hp
  refine ⟨le_trans ?_ hlb,ha,hb,hub.trans ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h1.trans (le_add_of_nonneg_right (Correction.acq_floor r hL).1)) W.γpos.le) (by norm_num)
  · have hh : scale r + acquisition r W.L ≤ 4*c*unitCost r := by
      linarith only [h2,ht,mul_le_mul_of_nonneg_right hc (zero_le_one.trans (unit_one h.pos))]
    unfold targetScale
    linarith only [mul_le_mul_of_nonneg_left hh W.γpos.le]

theorem necessary_infimum (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w*W.L)
    (hu : (classes W).ad ≤ c*W.γ*unitCost r) (ha : 576*c < Real.log ((BCH.ell r:ℝ)+1)) :
    (BCH.ell r:ℝ) ≤ W.L ∧ geoThreshold r ≤ 576*c*W.L := by
  have hl : 0 < W.L := by linarith [show 2 ≤ W.L from Acquisition.log_eight W.δpos he]
  have h1 := (equation_L37 h he hp).2.2.1
  apply threshold_required h.pos hl ha
  apply le_of_mul_le_mul_left _ W.γpos
  linarith only [h1,hu]

end
end PaperMath.Bridge
