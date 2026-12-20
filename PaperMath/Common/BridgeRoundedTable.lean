module

public import PaperMath.Common.BridgeRoundedPolicy
public import PaperMath.Common.BridgeRoundedSmall
public import PaperMath.Common.BridgeRoundedLinear
public import PaperMath.Common.BridgeRoundedGraphs

/-! N.2, F.7 and rows 1–2 of the table on p. 97. The width split, chosen labels, fees and actual observation caps hold together. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees LinearStageExecution FixedLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

namespace CostTable

theorem fixed (h : W.Access (W.residual + W.uSum)) :
    ∃ (V : Spaces W.stage) (D : LinearStageLessons.Data W.M W.stage V)
      (P : Strategy W (Rows W V → ZMod 2)),
      W.RationalChecks V ∧ Taught W D P ∧
      P.Capped (Correction.hardCap (Fintype.card ι) W.L) ∧
      P.fees ∈ (Limited.product W).linear ∧
      worst P.fees ≤ constant * W.γ * (W.residual + W.uSum) ∧
      worst P.fees ≤ 2048 * constant * (classes W).lin := by
  obtain ⟨V,D,P,hv,hp,hf,_,_,hu⟩ := proposition_45 W h
  obtain ⟨hc,hm⟩ := hp.hard h.1
  exact ⟨V,D,P,hv,hp,hc,hm,hf,hu⟩

open Rounded

theorem general (hp : W.Matched) (hr : W.Regime) :
    (∃ f ∈ (Limited.product W).initial, worst f ≤ D2.feeConstant * W.γ * W.phi) ∧
    (∃ g ∈ (Limited.product W).linear, worst g ≤ D2.feeConstant * W.γ * W.psi) := by
  by_cases hk : ∀ j, stageWidth W.stage j ≤ 4
  · obtain ⟨_,_,_,hm,hf,hg⟩ := small_blocks W hp hr hk
    have h : 1600 * W.γ ≤ D2.feeConstant * W.γ :=
      mul_le_mul_of_nonneg_right (by norm_num [D2.feeConstant]) W.γpos.le
    exact ⟨⟨_,(Limited.product W).linear_initial hm,hf.trans
      (mul_le_mul_of_nonneg_right h W.phi_pos.le)⟩,
      ⟨_,hm,hg.trans (mul_le_mul_of_nonneg_right h W.psi_pos.le)⟩⟩
  · obtain ⟨P,_,_,hi,hf⟩ := wide W hp hr hk
    obtain ⟨D,Q,_,hl,hg⟩ := linear_policy W hp hr
    exact ⟨⟨_,hi,hf⟩,⟨_,hl,hg⟩⟩

theorem compare_fee {γ T X Y : ℝ} (h : small * γ * T ≤ X)
    (hu : Y ≤ D2.feeConstant * γ * T) : Y ≤ D2.feeConstant / small * X := by
  apply hu.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (div_nonneg large_pos.le small_pos.le))
  exact le_of_eq (by have hs := small_pos; field_simp)

/-- Compare the two simultaneous bounded witnesses with optima over
the original classes, where no deterministic observation cap is required. -/
theorem appendix_N2 (hp : W.Matched) (hr : W.Regime) :
    let S := classes W
    W.Access (W.residual + W.uSum) ∧
    (∃ f ∈ (Limited.product W).initial,
      worst f ≤ D2.feeConstant / small * S.ad) ∧
    (∃ g ∈ (Limited.product W).linear,
      worst g ≤ D2.feeConstant / small * S.lin) := by
  obtain ⟨⟨f,hi,hf⟩,⟨g,hl,hg⟩⟩ := general W hp hr
  obtain ⟨⟨ha,_⟩,⟨hb,_⟩,_⟩ := theorem_31 W hp hr
  exact ⟨W.regime_46 hp hr,⟨_,hi,compare_fee ha hf⟩,⟨_,hl,compare_fee hb hg⟩⟩

end CostTable

end
end PaperMath.Bridge
