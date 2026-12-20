module

public import PaperMath.Common.BridgeLimited
public import PaperMath.Common.BridgeMain

/-! D.2 and N.2 in both confidence regimes. The upper witnesses come from the class with deterministic caps, while the lower bounds use unrestricted admissible protocols. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Limited
variable (W : Workflow ι ρ m)

open GeometricStageExecution in
theorem initial_witness (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    ∃ f ∈ (policies W).initial, ∀ x b,
      f x b ≤ W.γ * (10 * W.phi) + W.w * ∑ j, Bound W.M W.stage W.δ j := by
  obtain ⟨D,hD⟩ := exists_initial_stage_lessons W.M W.stage W.nonempty
  obtain ⟨P,_,_,hu,hr,hf⟩ := (geometricCells W D).bounded hL
  refine ⟨P.fees,initial P hr hu,fun x b => (hf x b).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hD W.γpos.le) le_rfl

theorem initial_upper {T : ℝ} (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hp : W.w * W.L ≤ 2 * W.γ) (ht : 1 ≤ T) (hf : W.phi ≤ T)
    (ha : proposal W ≤ 16 * W.L * T) :
    ∃ f ∈ (policies W).initial, ∀ x b, f x b ≤ D2.feeConstant * W.γ * T := by
  obtain ⟨f,hf',hb⟩ := initial_witness W hL
  have hl : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
  refine ⟨f,hf',fun x b => (hb x b).trans (le_trans ?_ (scalar W ht hp ha))⟩
  rw [D2.sum_stage_bounds _ _ _ (by have := W.large; omega)]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
    (by norm_num)) W.γpos.le) (mul_le_mul_of_nonneg_left ?_ W.wpos.le)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) le_rfl) le_rfl

open LinearStageExecution
theorem linear_witness (V : Spaces W.stage) (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hV : ∀ j, V j ≤ stageKnowledge (rowSpace W.M) W.stage j.val) :
    ∃ f ∈ (policies W).linear, ∀ x b, f x b ≤
      W.γ * ((∑ j, Module.finrank (ZMod 2) (V j) : ℕ):ℝ) +
      W.w * ∑ j, Bound W.M W.stage W.δ j V := by
  obtain ⟨D⟩ := LinearStageLessons.exists_data W.M W.stage V hV
  obtain ⟨P,_,he,hu,hr,hf⟩ := (linearCells W V D).bounded hL
  have heq (x) : P.encode (W.M.mulVec x) = D.matrix.mulVec x := by
    rw [he]; exact D.record_factorization x
  let L : P.Linear := {
    index := Rows W V
    S := D.matrix
    legal := D.matrix_legal
    only := fun x y h => (heq x).trans (h.trans (heq y).symm)
    read := id
    values := heq }
  exact ⟨P.fees,linear P hr L hu,hf⟩

theorem linear_upper {T : ℝ} (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hp : W.w * W.L ≤ 2 * W.γ) (ht : 1 ≤ T) (hf : W.psi ≤ T)
    (ha : proposal W ≤ 16 * W.L * T) :
    ∃ f ∈ (policies W).linear, ∀ x b, f x b ≤ D2.feeConstant * W.γ * T := by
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
    (∃ f ∈ (policies W).initial, ∀ x b, f x b ≤ D2.feeConstant * W.γ * W.phi) ∧
    (∃ g ∈ (policies W).linear, ∀ x b, g x b ≤ D2.feeConstant * W.γ * W.psi) := by
  have hL := Observation.regime_log_bound hr
  have hf : 1 ≤ W.phi := D2.one_le_workflowPhi W.M W.stage W.nonempty (count W).1
  have hg : W.phi ≤ W.psi := E1Upper.phi_le_workflowG _ _
  rcases hr with ⟨hk,hb⟩ | hgeo
  · obtain ⟨hs,_,hu⟩ := Majority.witness W hp.2 hb
    have hq := linear _ hs (Majority.empty W _) (short W hL)
    have hc : 112 * W.γ * Fintype.card ι ≤ D2.feeConstant * W.γ * W.phi := by
      have h := D2Fee.bounded_block_branch
        (D2.bounded_width_geometry W.M W.stage W.nonempty hk) W.γpos.le
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num [D2.feeConstant]) W.γpos.le) W.phi_pos.le)
    exact ⟨⟨_,(policies W).linear_initial hq,fun x b => (hu x b).trans hc⟩,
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


/-- In both branches the upper bounds hold for the same strategies that
have the stated cap. Lower bounds remain over all finite-fee policies. -/
theorem comparison (hp : W.Matched) (hr : W.Regime) :
    let S := classes W
    let T := policies W
    (small * W.γ * W.phi ≤ S.ad ∧ S.pre ≤ T.pre ∧
      T.pre ≤ D2.feeConstant * W.γ * W.phi) ∧
    (small * W.γ * W.psi ≤ S.lin ∧ S.lin ≤ T.lin ∧
      T.lin ≤ D2.feeConstant * W.γ * W.psi) := by
  obtain ⟨⟨f,hf,hfu⟩,⟨g,hg,hgu⟩⟩ := witnesses W hp hr
  have ha : ∀ p ∈ (classes W).initial, small * W.γ * W.phi ≤ worst p :=
    fun p h => ((presented W).ongoing p ((classes W).initial_ongoing h)).some.lower hp.1 hr
  have hb : ∀ p ∈ (classes W).linear, small * W.γ * W.psi ≤ worst p :=
    fun p h => ((presented W).linear p h).some.common_lower hp.1 hr
  obtain ⟨_,hi,hl⟩ := forget W (allowance W)
  have h := theorem_31 W hp hr
  exact ⟨⟨h.1.1,inclusion ha ⟨f,hf⟩ hi,
    (Fees.upper (fun p hx => ha p (hi hx)) hf).trans ((worst_le f).mpr hfu)⟩,
    ⟨h.2.1.1,inclusion hb ⟨g,hg⟩ hl,
    (Fees.upper (fun p hx => hb p (hl hx)) hg).trans ((worst_le g).mpr hgu)⟩⟩

end Limited

end
end PaperMath.Bridge
