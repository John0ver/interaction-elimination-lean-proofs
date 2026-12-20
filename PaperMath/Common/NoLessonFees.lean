module

public import PaperMath.Common.CalibrationWorkflow
public import PaperMath.Common.NarrowMajority

/-! The no-lesson baseline, including arbitrary private abandonment
in the lower bound and stopped coordinate majorities for the upper. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open Observation
open scoped Classical
variable {ι ρ κ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {b : Bool}

theorem zero_residual (K : Matrix κ ι (ZMod 2)) (t : ι → Fin m)
    (hk : rowSpace K = ⊥) : workflowTker K t = (Fintype.card ι:ℝ) := by
  have h (j : Fin m) : stageKnowledge (rowSpace K) t j.val = ⊥ := by
    simp [stageKnowledge,prefixKnowledge,hk]
  simp only [workflowTker,h,orthogonal_bot,Submodule.top_coe,tau_univ]
  exact (Nat.cast_sum (R := ℝ) Finset.univ (stageWidth t)).symm.trans
    (congrArg Nat.cast (stageWidth_sum t))

theorem LinearPresentation.zero_lower (Z : W.LinearPresentation f b)
    (hs : rowSpace Z.S = ⊥)
    (hp : W.γ/2 ≤ W.w * W.L) (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    W.γ / (4 * Real.log 7) * Fintype.card ι ≤ worst f := by
  let _ := Z.finite
  have h := Z.C.appendix_E6 Z.S Z.label Z.code W.large W.wpos W.γpos
    Z.budget W.δpos hl Z.reliable
  rw [zero_residual _ _ hs] at h
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  have he : W.γ / (4 * Real.log 7) ≤ W.w * W.L / (2 * Real.log 7) := by
    field_simp
    linarith
  exact ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left (mul_nonneg W.γpos.le (by positivity)))).trans h

theorem zero_upper (hp : W.w * W.L ≤ 2 * W.γ)
    (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    worst (majorityProfile W.stage W.p W.δ W.w) ≤ 400 * W.γ * Fintype.card ι := by
  apply (W.logarithmic_majority hl).2.2.2.trans
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end
end PaperMath.Fees.Workflow
