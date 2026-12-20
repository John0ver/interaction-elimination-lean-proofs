module

public import PaperMath.Common.BridgeProduct
public import PaperMath.Common.NarrowMajority

/-! N.2 and F.7. The original no-message majority lesson works in either confidence regime at widths at most four. -/
@[expose] public section
namespace PaperMath.Bridge.Rounded
noncomputable section
open scoped Classical
open Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

open BoundedBlock
abbrev smallLesson := (Majority.lesson W (samples (Fintype.card ι) W.δ)).policy

/-- The zero-bit lesson of F.7 is valid for either sufficient condition in
(2.8) whenever the actual maximum width is at most four. -/
theorem small_blocks (hp : W.Matched) (hr : W.Regime)
    (hk : ∀ j, stageWidth W.stage j ≤ 4) :
    let P := smallLesson W
    P.width = 0 ∧ P.Safe ∧ P.Capped (allowance W) ∧
    P.fees ∈ (Limited.product W).linear ∧
    worst P.fees ≤ 1600 * W.γ * W.phi ∧ worst P.fees ≤ 1600 * W.γ * W.psi := by
  have hL := Observation.regime_log_bound hr
  obtain ⟨herr,hN⟩ := logarithmic_samples W.large W.δpos hL
  obtain ⟨hs,hf⟩ := Majority.feasible W _ (samples_pos _ _) herr
  have hc := Limited.short W hL
  have he := (Limited.mono W (Limited.product_bound W hL)).2
    (Limited.linear _ hs (Majority.empty W _) hc)
  have hg := D2.bounded_width_geometry W.M W.stage W.nonempty hk
  have hu : worst (smallLesson W).fees ≤ 1600 * W.γ * W.phi := by
    apply (worst_le _).mpr
    intro x b
    apply (hf x b).trans
    change _ ≤ 200 * W.L at hN
    have ha := mul_le_mul_of_nonneg_left hN
      (mul_nonneg W.wpos.le (Nat.cast_nonneg (Fintype.card ι)))
    have hc' := mul_le_mul_of_nonneg_right hp.2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith only [ha,hc',mul_le_mul_of_nonneg_left hg W.γpos.le]
  exact ⟨rfl,hs,hc,he,hu,hu.trans (mul_le_mul_of_nonneg_left W.phi_le_psi
    (mul_nonneg (by norm_num) W.γpos.le))⟩

end
end PaperMath.Bridge.Rounded
