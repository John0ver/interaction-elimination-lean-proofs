module

public import PaperMath.Common.BridgeFixed
public import PaperMath.Common.BridgeProduct
public import PaperMath.Common.RationalScore

/-! F.7. Exact rational minimization on subspaces gives a fixed label, realized by the same policy for the observation and fee bounds. -/
@[expose] public section
namespace PaperMath.Bridge.Rounded
noncomputable section
open scoped Classical
open Fees LinearStageExecution RationalVertex FixedLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

abbrev subspaces := selectedV W.M W.stage

theorem rational_choice (j : Fin m) :
    let K := stageKnowledge (rowSpace W.M) W.stage j.val
    subspaces W j ≤ K ∧
    (∀ V ≤ K, linearScore (subspaces W j) ≤ linearScore V) ∧
    (linearScore (subspaces W j) : ℝ) = geometricG K := by
  refine ⟨(optimalSubspace_spec _).1,?_,linearScore_eq _⟩
  intro V hv
  rw [← Rat.cast_le (K := ℝ),linearScore_eq,linearScore_eq]
  exact (optimalSubspace_spec _).2 V hv

theorem linear_policy (hp : W.Matched) (hr : W.Regime) :
    ∃ (D : LinearStageLessons.Data W.M W.stage (subspaces W))
      (P : Strategy W (Rows W (subspaces W) → ZMod 2)),
      Taught W D P ∧ P.fees ∈ (Limited.product W).linear ∧
      worst P.fees ≤ D2.feeConstant * W.γ * W.psi := by
  have hL := Observation.regime_log_bound hr
  have ht : 1 ≤ W.psi :=
    (D2.one_le_workflowPhi W.M W.stage W.nonempty (count W).1).trans W.phi_le_psi
  have hl : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
  have ha : proposal W ≤ 16 * W.L * W.psi :=
    (W.regime_proposal hr).trans (mul_le_mul_of_nonneg_left W.phi_le_psi (by positivity))
  obtain ⟨D⟩ := LinearStageLessons.exists_data W.M W.stage (subspaces W)
    (fun j => (rational_choice W j).1)
  obtain ⟨P,hP,hf⟩ := prescribed W D hL
  have hb : size (subspaces W) ≤ W.psi := E1Upper.sum_dimensions_le _ _
  have hm : mass (subspaces W) ≤ W.psi := E1Upper.sum_tau_le _ _
  refine ⟨D,P,hP,hP.product hL,hf.trans (le_trans ?_ (scalar W ht hp.2 ha))⟩
  refine add_le_add (mul_le_mul_of_nonneg_left (hb.trans (by linarith)) W.γpos.le)
    (mul_le_mul_of_nonneg_left ?_ W.wpos.le)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  linarith only [mul_le_mul_of_nonneg_left hm hl,mul_nonneg hl (zero_le_one.trans ht)]

end
end PaperMath.Bridge.Rounded
