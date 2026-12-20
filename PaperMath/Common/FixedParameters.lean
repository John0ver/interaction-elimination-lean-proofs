module

public import PaperMath.Common.FixedLower
public import PaperMath.Common.BCHLift
public import PaperMath.Common.FixedAbsorb

/-! F.25–F.26 and 4.6. Both acquisition conditions follow from either
branch of 2.8. No hypothesis on a geometric optimizer is needed in F.1. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open FixedLesson LinearStageExecution Observation
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

abbrev uSum := U W.stage
abbrev d := deficiency W.M
abbrev residual := workflowTker W.M W.stage
abbrev proposal := RankSums.P (stageWidth W.stage)

def Access (T : ℝ) : Prop :=
  Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L ∧ W.Matched ∧ W.proposal ≤ 64 * W.L * T

abbrev Lifts := ∀ j, BCH.Lift (space W.M W.stage j)
def checkFamily (D : W.Lifts) : Spaces W.stage := fun j => (D j).V

theorem family_exists : Nonempty W.Lifts :=
  ⟨fun j => Classical.choice (BCH.exists_lift (space W.M W.stage j))⟩

include W in
theorem one_le_m : 1 ≤ m :=
  (D2.block_count_bounds W.stage W.nonempty (by have := W.large; omega)).1

theorem one_le_uSum : 1 ≤ W.uSum := one_le_U W.stage W.nonempty W.one_le_m

theorem checkFamily_legal (D : W.Lifts) (j : Fin m) :
    W.checkFamily D j ≤ space W.M W.stage j := (D j).legal

theorem checkFamily_cost [Fintype ρ] (D : W.Lifts) :
    (∑ j, linearObjective (W.checkFamily D j)) ≤ W.d + 4 * W.uSum :=
  aggregate_deficiency W.M W.stage _ (fun j => (D j).appendix_F28)

theorem psi_le_nullity [Fintype ρ] : W.psi ≤ 4 * (W.d + W.uSum) := by
  obtain ⟨D⟩ := W.family_exists
  have h : W.psi ≤ W.d + 4 * W.uSum := le_trans
    (objective_lower W.M W.stage (W.checkFamily D) (W.checkFamily_legal D)) (W.checkFamily_cost D)
  linarith [show 0 ≤ W.d from deficiency_nonneg _]

theorem psi_le_residual : W.psi ≤ 4 * (W.residual + W.uSum) := by
  have h : W.psi ≤ W.residual + 3 * W.uSum := (residual_sum W.M W.stage).2
  linarith [show 0 ≤ W.residual from workflowTker_nonneg _ _,W.one_le_uSum]

theorem phi_le_psi : W.phi ≤ W.psi := E1Upper.phi_le_workflowG _ _

theorem regime_proposal (hr : W.Regime) :
    W.proposal ≤ 16 * W.L * W.phi := by
  have hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L := regime_log_bound hr
  have hl0 : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ Fintype.card ι + 1)).trans hl
  rcases hr with ⟨hk,_⟩ | hgeo
  · have h := RankSums.P_le_total_mul_log (stageWidth W.stage)
    rw [← Nat.cast_sum,stageWidth_sum] at h
    have h1 : (Fintype.card ι:ℝ) ≤ 4 * W.phi :=
      D2.bounded_width_geometry W.M W.stage W.nonempty hk
    have h2 : W.proposal ≤ (Fintype.card ι:ℝ) * W.L :=
      h.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    linarith only [h2,mul_le_mul_of_nonneg_right h1 hl0,mul_nonneg hl0 W.phi_pos.le]
  · have hd : W.proposal / (16 * W.phi) ≤ W.L := (le_max_right _ _).trans hgeo.1
    have hp := W.phi_pos
    linarith only [(div_le_iff₀ (by positivity)).mp hd]

theorem access_of_regime (hp : W.Matched) (hr : W.Regime) {T : ℝ}
    (ht : W.psi ≤ 4*T) : W.Access T := by
  have hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L := regime_log_bound hr
  have h0 : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ Fintype.card ι + 1)).trans hl
  exact ⟨hl,hp,by linarith only [W.regime_proposal hr,
    mul_le_mul_of_nonneg_left (W.phi_le_psi.trans ht) h0]⟩

theorem regime_F26 [Fintype ρ] (hp : W.Matched) (hr : W.Regime) :
    W.Access (W.d + W.uSum) := W.access_of_regime hp hr W.psi_le_nullity

theorem regime_46 (hp : W.Matched) (hr : W.Regime) :
    W.Access (W.residual + W.uSum) := W.access_of_regime hp hr W.psi_le_residual

end
end PaperMath.Fees.Workflow
