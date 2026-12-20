module

public import PaperMath.Appendix.L6
public import PaperMath.Appendix.L7
public import PaperMath.Common.GraphCost

/-! L.47–L.48. Bound the one-time label price and the three observation terms separately, for any allowed noise and confidence. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees JIsolation
variable {g : ℕ} {ℓ w γ : ℝ}

theorem HighGirth.scales (h : HighGirth D g) (hl : 2 ≤ ℓ) :
    (scale r + acquisition r ℓ) / 40 ≤ mass D + acquisition r ℓ ∧
    mass D + acquisition r ℓ ≤ 32 * (scale r + acquisition r ℓ) := by
  obtain ⟨ha,hb⟩ := unit_compare h.pos
  have hc := (Correction.acq_floor r hl).1
  have hd := h.unit_mass
  constructor <;> linarith

theorem HighGirth.rank_price (h : HighGirth D g) (P : Boundary D g) {b : ℕ}
    (hb : (b:ℝ) ≤ P.bits + 8*(acquisition r ℓ + BCH.ell r)) :
    (b:ℝ) ≤ 8 * (mass D + acquisition r ℓ) := by
  linarith only [hb,h.rank_cost P,h.one_mass]

theorem residual_fallback (hr : 1 ≤ r) (hl : 2 ≤ ℓ) (hw : 0 < w)
    (hp : w*ℓ ≤ 2*γ) : w * ((ℓ+Real.log r)/(r:ℝ)^2) ≤ 2*γ := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  apply le_trans _ hp
  apply mul_le_mul_of_nonneg_left _ hw.le
  rw [div_le_iff₀ (by positivity)]
  have hlog := Real.log_le_sub_one_of_pos hr0
  have hs : (r:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  linarith only [hlog,mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ ℓ),
    mul_le_mul_of_nonneg_right (show 1 ≤ ℓ by linarith) (sub_nonneg.mpr hr')]

theorem HighGirth.observation_price (h : HighGirth D g) (hl : 2 ≤ ℓ)
    (hw : 0 < w) (hγ : 0 < γ) (hp : w*ℓ ≤ 2*γ) :
    w * (r*Real.log (ℓ+1)) ≤ 2*γ*acquisition r ℓ ∧
    w * ((r:ℝ)*ℓ/g) ≤ 2*γ*((r:ℝ)/g) ∧ 2*γ*((r:ℝ)/g) ≤ 1280*γ*mass D ∧
    w * ((ℓ+Real.log r)/(r:ℝ)^2) ≤ 2*γ*mass D := by
  refine ⟨?_,?_,?_,?_⟩
  · have ha := Correction.price_mul (R := r) hw.le hp hl (by norm_num : (0:ℝ)≤1)
      (le_of_eq (one_mul _).symm)
    linarith only [ha]
  · exact (le_of_eq (by ring : w*((r:ℝ)*ℓ/g) = w*ℓ*((r:ℝ)/g))).trans
      (mul_le_mul_of_nonneg_right hp (by positivity))
  · linarith only [mul_le_mul_of_nonneg_left h.ratio_mass hγ.le]
  · exact (residual_fallback h.pos hl hw hp).trans
      (le_mul_of_one_le_right (by positivity) h.one_mass)

theorem HighGirth.graph_price (h : HighGirth D g) (hl : 2 ≤ ℓ)
    (hw : 0 < w) (hγ : 0 < γ) (hp : w*ℓ ≤ 2*γ) {b : ℕ}
    (hb : (b:ℝ) ≤ 8 * (mass D + acquisition r ℓ)) :
    γ*b + w*graphCharge r g ℓ ≤ 2^45 * γ * (mass D + acquisition r ℓ) := by
  obtain ⟨h1,h2,h3,h4⟩ := h.observation_price hl hw hγ hp
  have hm := mul_nonneg hγ.le (zero_le_one.trans h.one_mass)
  have ha := mul_nonneg hγ.le (Correction.acq_floor r hl).1
  unfold graphCharge
  linarith only [h1,h2.trans h3,h4,hm,ha,mul_le_mul_of_nonneg_left hb hγ.le]

end
end PaperMath.Graph
