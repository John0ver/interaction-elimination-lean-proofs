module

public import PaperMath.Common.BridgeKPolicy

/-! K.12–K.14. The proposal and fallback are absorbed separately. The coefficient in the converse is exactly γ / (4 log 7), independently of the proposal hypothesis. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson LinearStageExecution


namespace ResidualLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

variable (W : Workflow ι ρ m)

theorem positive (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) : 0 < W.L := by
  have hr : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast W.large
  exact (Real.log_pos (by linarith : (1:ℝ) < Fintype.card ι + 1)).trans_le hL

theorem appendix_K12 {V : Spaces W.stage} (A : Weights W V) (hm : W.Matched) :
    W.γ * size V + W.w * ((2^34:ℝ) *
      (W.L * mass V + W.proposal + W.L / (Fintype.card ι:ℝ)^2)) ≤
    (3+6*2^34:ℝ) * (W.γ * (W.residual + W.uSum) +
      W.w * W.proposal + W.w * W.L / (Fintype.card ι:ℝ)^2) := by
  have hs := (cost_split V).le.trans (W.residual_cost A.rational)
  have ht : 0 ≤ W.residual := workflowTker_nonneg _ _
  have hb : size V ≤ 3 * (W.residual + W.uSum) := by linarith [mass_nonneg V]
  have ha : mass V ≤ 3 * (W.residual + W.uSum) := by linarith [size_nonneg V]
  have hp : 0 ≤ W.proposal := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by simp))
  have hw : 0 ≤ W.w*W.L := (by linarith [hm.1,W.γpos])
  have he : W.w * (W.L / (Fintype.card ι:ℝ)^2) =
      W.w * W.L / (Fintype.card ι:ℝ)^2 := (mul_div_assoc _ _ _).symm
  linarith only [mul_le_mul_of_nonneg_left hb W.γpos.le,
    mul_le_mul_of_nonneg_left ha W.γpos.le,mul_le_mul_of_nonneg_right hm.2 (mass_nonneg V),
    he,mul_nonneg W.wpos.le hp, div_nonneg hw (sq_nonneg (Fintype.card ι:ℝ))]

theorem appendix_K13 (hp : W.Access (W.residual + W.uSum)) :
    (W.w * W.proposal ≤ 2 * W.γ * W.proposal / W.L ∧
      2 * W.γ * W.proposal / W.L ≤ 128 * W.γ * (W.residual + W.uSum)) ∧
    (W.w * W.L / (Fintype.card ι:ℝ)^2 ≤ 2 * W.γ / (Fintype.card ι:ℝ)^2 ∧
      2 * W.γ / (Fintype.card ι:ℝ)^2 ≤ 2 * W.γ * (W.residual + W.uSum)) := by
  have hl := positive W hp.1
  have hpr : 0 ≤ W.proposal := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by simp))
  have hr : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast W.large
  have ht : 0 ≤ W.residual := workflowTker_nonneg _ _
  refine ⟨⟨(le_div_iff₀ hl).mpr ?_,(div_le_iff₀ hl).mpr ?_⟩,
    div_le_div_of_nonneg_right hp.2.1.2 (sq_nonneg _),?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hp.2.1.2 hpr]
  · linarith only [mul_le_mul_of_nonneg_left hp.2.2 W.γpos.le]
  · have hg := W.γpos
    exact (div_le_self (by positivity) (one_le_pow₀ (by linarith))).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [W.one_le_uSum]))

theorem appendix_K14 (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hp : W.γ/2 ≤ W.w * W.L) :
    W.γ / 2048 * (W.residual + W.uSum) ≤ W.γ / (4 * Real.log 7) * W.psi ∧
    W.γ / (4 * Real.log 7) * W.psi ≤ (AllFees.cost W .linear).toReal ∧
    ∀ P : Admissible W, Nonempty P.Linear →
      ENNReal.ofReal (W.γ / (4 * Real.log 7) * W.psi) ≤ P.value := by
  have h : W.γ / (4 * Real.log 7) * W.psi ≤ (classes W).lin := by
    apply Fees.lower (AllFees.feasible W)
    intro f hf
    obtain ⟨T⟩ := (presented W).linear _ hf
    exact T.appendix_F31 hp hL
  refine ⟨W.comparison_47.1.trans ?_,by rw [(AllFees.finite W .linear).2]; exact h,?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left W.γpos.le
      (by have := Real.log_pos (by norm_num : (1:ℝ)<7); positivity)
      (by linarith [BSC.log_seven_lt_two])) W.psi_pos.le
  · intro P hP
    have hc := (AllFees.all_three W).2.2
    exact (ENNReal.ofReal_le_ofReal h).trans (hc.ge.trans
      (iInf_le_of_le P (iInf_le _ hP)))

end ResidualLesson

end
end PaperMath.Bridge
