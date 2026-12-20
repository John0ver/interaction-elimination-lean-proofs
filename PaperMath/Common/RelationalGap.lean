module

public import PaperMath.Common.RelationalScale

/-! N.15 compares two lower bounds. It does not assume either one
gives the optimum for a new policy class. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open Fees BCH Masked Filter Topology
variable {m r : ℕ} {γ : ℝ}

theorem offset_product (hr : 16 ≤ r) :
    (count r:ℝ) * fourth r ≤ 2 * Real.sqrt r := by
  have h := mul_le_mul_of_nonneg_right (count_bounds hr).2.2.2
    (show 0 ≤ fourth r from Real.sqrt_nonneg _)
  linarith only [h,fourth_sq r]

theorem ratio_tends_zero : Tendsto (fun r => 8 / fourth r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop fourth_large

theorem gap_grows : Tendsto (fun r => small / 8 * fourth r) atTop atTop :=
  Tendsto.const_mul_atTop (div_pos small_pos (by norm_num)) fourth_large

namespace Components
variable (T : Forest r (count r)) (P : Mask m r (Fin (r-count r))) (B : Setup m r γ)

theorem ratio_product :
    let W := B.job T.Q P
    W.residual * fourth r ≤ 8 * W.phi := by
  have hl := B.lower_phi T.Q P
  have h := mul_le_mul_of_nonneg_left (offset_product B.wide) (Nat.cast_nonneg (α := ℝ) m)
  have he : (B.job T.Q P).residual = (m:ℝ)*count r := (T.appendix_N13 P B.pos).2.2.2.1
  dsimp only
  rw [he]
  linarith only [hl,h]

theorem ratio :
    let W := B.job T.Q P
    W.residual / W.phi ≤ 8 / fourth r ∧
    8 / fourth r = 8 * (r:ℝ)^(-(1:ℝ)/4) := by
  have hp : 0 < fourth r := by linarith [two_le B.wide]
  refine ⟨(div_le_div_iff₀ (B.job T.Q P).phi_pos hp).mpr (T.ratio_product P B),?_⟩
  rw [fourth_eq,div_eq_mul_inv,← Real.rpow_neg (Nat.cast_nonneg _),neg_div]

theorem gap :
    let W := B.job T.Q P
    small / 8 * fourth r * (W.w * W.L / (2 * Real.log 7) * W.residual) ≤
      small * γ * W.phi := by
  let W := B.job T.Q P
  have hl : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 7)
  have h1 : W.w * W.L / (2 * Real.log 7) ≤ γ := by
    rw [div_le_iff₀ (by positivity)]
    change γ * price m r * L m r ≤ _
    rw [mul_assoc,price_eq B.blocks B.pos]
    exact mul_le_mul_of_nonneg_left (by linarith only [h2,hl]) B.positive.le
  have hp := small_pos
  have hg := B.positive
  have hn := two_le B.wide
  have h0 : 0 ≤ W.residual := workflowTker_nonneg _ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h0)
    (show 0 ≤ small / 8 * fourth r by positivity)).trans
  have hx : W.residual * fourth r ≤ 8 * W.phi := T.ratio_product P B
  change _ ≤ small * γ * W.phi
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hp.le hg.le)]

end Components
end
end PaperMath.Relational
