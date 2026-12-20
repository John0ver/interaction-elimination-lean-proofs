module

public import PaperMath.Common.BridgeGeometry
public import PaperMath.Common.BridgeLabels
public import PaperMath.Common.BridgeMajority

/-! Theorem 3.1 for the transcript-defined classes. Both upper witnesses belong to the classes by construction. The lower bounds apply to every admissible finite-fee model. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees LinearStageExecution
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

variable (W : Workflow ι ρ m)

theorem linear_upper {T : ℝ} (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hp : W.w * W.L ≤ 2 * W.γ) (ht : 1 ≤ T) (hf : W.psi ≤ T)
    (ha : proposal W ≤ 16 * W.L * T) :
    ∃ f ∈ (classes W).linear, ∀ x b, f x b ≤ D2.feeConstant * W.γ * T := by
  obtain ⟨f,hf',hb⟩ := linear_witness W (selectedV W.M W.stage) hL
    (fun _ => (optimalSubspace_spec _).1)
  have hl : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
  have hd := (E1Upper.sum_dimensions_le W.M W.stage).trans hf
  have hτ := (E1Upper.sum_tau_le W.M W.stage).trans hf
  have hm : W.L * (∑ j, stageTau W.M W.stage j) ≤ 2 * W.L * T := by
    linarith only [mul_le_mul_of_nonneg_left hτ hl,mul_nonneg hl (zero_le_one.trans ht)]
  refine ⟨f,hf',fun x b => (hb x b).trans (le_trans ?_ (scalar W ht hp ha))⟩
  rw [E1Upper.sum_stage_bounds _ _ _ (by have := W.large; omega)]
  refine add_le_add (mul_le_mul_of_nonneg_left (hd.trans (by linarith)) W.γpos.le)
    (mul_le_mul_of_nonneg_left ?_ W.wpos.le)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (add_le_add hm le_rfl) le_rfl

theorem witnesses (hp : W.Matched) (hr : W.Regime) :
    (∃ f ∈ (classes W).initial, ∀ x b, f x b ≤ D2.feeConstant * W.γ * W.phi) ∧
    (∃ g ∈ (classes W).linear, ∀ x b, g x b ≤ D2.feeConstant * W.γ * W.psi) := by
  have hL := Observation.regime_log_bound hr
  have hf : 1 ≤ W.phi := D2.one_le_workflowPhi W.M W.stage W.nonempty (count W).1
  have hg : W.phi ≤ W.psi := E1Upper.phi_le_workflowG _ _
  rcases hr with ⟨hk,hb⟩ | hgeo
  · obtain ⟨_,hq,hu⟩ := Majority.witness W hp.2 hb
    have hc : 112 * W.γ * Fintype.card ι ≤ D2.feeConstant * W.γ * W.phi := by
      have h := D2Fee.bounded_block_branch
        (D2.bounded_width_geometry W.M W.stage W.nonempty hk) W.γpos.le
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num [D2.feeConstant]) W.γpos.le) W.phi_pos.le)
    exact ⟨⟨_,(classes W).linear_initial hq,fun x b => (hu x b).trans hc⟩,
      ⟨_,hq,fun x b => ((hu x b).trans hc).trans
        (mul_le_mul_of_nonneg_left hg (mul_nonneg large_pos.le W.γpos.le))⟩⟩
  · have hdiv := (le_max_right _ _).trans hgeo.1
    have hs := (div_le_iff₀ (by linarith : 0 < 16 * W.phi)).mp hdiv
    have ha : proposal W ≤ 16 * W.L * W.phi := by
      unfold proposal
      change RankSums.P (stageWidth W.stage) ≤ W.L * (16 * W.phi) at hs
      linarith only [hs]
    have hl : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
    exact ⟨initial_upper W hL hp.2 hf le_rfl ha,
      linear_upper W hL hp.2 (hf.trans hg) le_rfl
        (ha.trans (mul_le_mul_of_nonneg_left hg (by positivity)))⟩

theorem theorem_31 (hp : W.Matched) (hr : W.Regime) :
    let S := classes W
    (small * W.γ * W.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ D2.feeConstant * W.γ * W.phi) ∧
    (small * W.γ * W.psi ≤ S.lin ∧ S.lin ≤ D2.feeConstant * W.γ * W.psi) ∧
    S.pre ≤ S.lin := by
  obtain ⟨⟨f,hf,hfu⟩,⟨g,hg,hgu⟩⟩ := witnesses W hp hr
  apply (classes W).compare _ _ hf hg hfu hgu
  · intro f h
    obtain ⟨D⟩ := (presented W).ongoing _ h
    exact D.lower hp.1 hr
  · intro g h
    obtain ⟨D⟩ := (presented W).linear _ h
    exact D.common_lower hp.1 hr

end
end PaperMath.Bridge
