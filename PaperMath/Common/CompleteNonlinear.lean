module

public import PaperMath.Common.CompleteAcquisition
public import PaperMath.Appendix.H1

/-! J.3 and J.37. The geometric lower bound is invoked only above
the full-cell threshold. The acquisition lower bound handles smaller L. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open JIsolation
variable {R : ℕ} {x y : ℝ}

theorem acquisition_anti (R : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
    acquisition R y ≤ acquisition R x := by
  have hy := hx.trans_le hxy
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (y+1)/(x+1) by positivity)
  rw [Real.log_div (by positivity) (by positivity),le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at h1
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (x+1)⁻¹ by positivity)
  rw [Real.log_inv,← one_div,le_sub_iff_add_le,le_div_iff₀ (by positivity)] at h2
  have h : Real.log (y+1)/y ≤ Real.log (x+1)/x := by
    rw [div_le_div_iff₀ hy hx]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < x+1)
    linarith only [mul_le_mul_of_nonneg_left h1 hx.le,
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hxy)]
  rw [acquisition,acquisition,mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem acquisition_high (hr : 16 ≤ R) (hx : R ≤ x) : acquisition R x ≤ fullF R := by
  have hr0 : (0:ℝ)<R := Nat.cast_pos.mpr (by omega)
  apply (acquisition_anti R hr0 hx).trans
  rw [acquisition,mul_comm,mul_div_cancel_right₀ _ hr0.ne']
  exact (appendix_J31 R hr).1.trans (appendix_J31 R hr).2

theorem acquisition_low (hr : 16 ≤ R) (hx : 0 < x) (hxf : x ≤ fullF R) :
    fullF R ≤ 48*acquisition R x := by
  linarith only [(appendix_J32 R hr).trans (acquisition_anti R hx hxf)]

end
end PaperMath.Complete

namespace PaperMath.Fees.Workflow.Presentation
noncomputable section
open Complete JIsolation
variable {R : ℕ} {ρ : Type*} {W : Workflow (Fin R) ρ 1}
    {f : Profile (Fin R)} {b : Bool} (Z : W.Presentation f b)

include Z

theorem appendix_J3 (hm : rowSpace W.M = ⊤) (hp : W.γ/2 ≤ W.w * W.L)
    (hL : fullF R ≤ W.L) : W.γ * fullF R / 2^14 ≤ worst f := by
  have hr : 16 ≤ R := by simpa using W.large
  have hlog : Real.log ((Fintype.card (Fin R):ℝ)+1) ≤ W.L := by
    rw [Fintype.card_fin]
    exact ((appendix_J31 R hr).1.trans (appendix_J31 R hr).2).trans hL
  have hphi : workflowPhi Z.X.M Z.X.stage = fullF R := by
    rw [OneBlock.phi,Z.matrix_eq,hm]
  rw [← hphi]
  exact Z.C.appendix_B3 (by rw [Z.stage_eq]; exact W.nonempty)
    W.large W.wpos W.γpos Z.budget W.δpos hp Z.reliable hlog
    (by rw [hphi]; exact hL.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (workflowTker_nonneg _ _))))

theorem appendix_J37 (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8)
    (hp : W.γ/2 ≤ W.w * W.L) :
    W.γ * (fullF R + JIsolation.acquisition R W.L) / 2^15 ≤ worst f := by
  have hr : 16 ≤ R := by simpa using W.large
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have hg := W.γpos.le
  have ha := mul_nonneg hg (Correction.acq_floor R hL).1
  by_cases h : W.L ≤ R
  · have hc := Z.appendix_J36 he hp h
    rcases le_total W.L (fullF R) with hl | hl
    · linarith only [ha,hc,mul_le_mul_of_nonneg_left
        (acquisition_low hr (by linarith : 0 < W.L) hl) hg]
    · linarith only [ha,hc,Z.appendix_J3 hm hp hl]
  · have hf : fullF R ≤ W.L := (Acquisition.F_le_card _).trans (le_of_not_ge h)
    linarith only [Z.appendix_J3 hm hp hf,mul_le_mul_of_nonneg_left
      (acquisition_high hr (le_of_not_ge h)) hg]

end
end PaperMath.Fees.Workflow.Presentation
