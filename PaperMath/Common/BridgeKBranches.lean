module

public import PaperMath.Common.BridgeAllMain
public import PaperMath.Common.BridgeFixed

/-! K.15. Keep the two branches separate, including the constants 48 and 64 and the narrow-block logarithmic comparison. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson LinearStageExecution


namespace ResidualLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

theorem appendix_K15 :
    W.phi ≤ W.psi ∧ W.psi ≤ W.residual + 3 * W.uSum ∧
      W.residual + 3 * W.uSum ≤ 3 * (W.residual + W.uSum) :=
  ⟨W.phi_le_psi,(residual_sum W.M W.stage).2,by
    linarith only [show 0 ≤ W.residual from workflowTker_nonneg _ _]⟩

theorem geometric (h : GeometricConfidenceBranch (Fintype.card ι) W.phi W.proposal
    W.residual W.L) :
    W.proposal ≤ 48 * W.L * (W.residual + W.uSum) := by
  have hl : 0 ≤ W.L :=
    (Real.log_nonneg (by simp : (1:ℝ) ≤ Fintype.card ι + 1)).trans ((le_max_left _ _).trans h.1)
  obtain ⟨h₁,h₂,h₃⟩ := appendix_K15 W
  linarith only [W.regime_proposal (Or.inr h),
    mul_le_mul_of_nonneg_left (h₁.trans (h₂.trans h₃)) hl]

theorem narrow (hk : ∀ j, stageWidth W.stage j ≤ 4)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    ((Fintype.card ι:ℝ)/2 ≤ RankSums.Q (stageWidth W.stage) ∧
      RankSums.Q (stageWidth W.stage) ≤ W.uSum) ∧
    W.proposal ≤ (Fintype.card ι:ℝ) * Real.log 5 ∧
    W.proposal ≤ 64 * W.L * (W.residual + W.uSum) := by
  have hw : (∑ j, (stageWidth W.stage j:ℝ)) = (Fintype.card ι:ℝ) := by
    rw [← Nat.cast_sum,stageWidth_sum]
  have hq : (Fintype.card ι:ℝ) / 2 ≤ RankSums.Q (stageWidth W.stage) := by
    rw [← hw,Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have h : (stageWidth W.stage j:ℝ) ≤ 4 := by exact_mod_cast hk j
    exact Real.le_sqrt_of_sq_le (by nlinarith [Nat.cast_nonneg (α := ℝ) (stageWidth W.stage j)])
  have hu : RankSums.Q (stageWidth W.stage) ≤ W.uSum :=
    Finset.sum_le_sum fun j _ => sqrt_le_scale (W.nonempty j)
  have hp : W.proposal ≤ (Fintype.card ι:ℝ) * Real.log 5 := by
    rw [← hw,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) ?_) (Nat.cast_nonneg _)
    have h : (stageWidth W.stage j:ℝ) ≤ 4 := by exact_mod_cast hk j
    linarith
  refine ⟨⟨hq,hu⟩,hp,hp.trans ?_⟩
  have hr : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast W.large
  have h₅ : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hl : 8 * Real.log 5 ≤ W.L :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by norm_num)).trans hL
  have hu' : (Fintype.card ι:ℝ)/2 ≤ W.residual + W.uSum :=
    (hq.trans hu).trans (le_add_of_nonneg_left (workflowTker_nonneg _ _))
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)),
    mul_le_mul_of_nonneg_left hu' (by linarith : 0 ≤ W.L),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) h₅]

theorem hypotheses_46 (hp : W.Matched) (h : W.Regime) :
    Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L ∧
    1/2 ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ 2 ∧
    W.proposal ≤ 64 * W.L * (W.residual + W.uSum) := by
  obtain ⟨h₁,h₂⟩ := (AllFees.matched_iff W).mp hp
  have hl := Observation.regime_log_bound h
  refine ⟨hl,h₁,h₂,?_⟩
  rcases h with ⟨hk,hc⟩ | hg
  · exact (narrow W hk hc).2.2
  · have hd : 0 ≤ W.L :=
      (Real.log_nonneg (by simp : (1:ℝ) ≤ Fintype.card ι + 1)).trans hl
    have ht : 0 ≤ W.residual := workflowTker_nonneg _ _
    linarith only [geometric W hg,mul_nonneg hd
      (show 0 ≤ W.residual + W.uSum by linarith [W.one_le_uSum])]

end ResidualLesson

end
end PaperMath.Bridge
