module

public import PaperMath.Common.BridgeDesignRank
public import PaperMath.Common.BridgeProduct

/-! N.3. A bounded actual fixed lesson for a general binary code and the lower bound for a coordinate record of equal rank. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Design
variable {ρ κ : Type*} {r d : ℕ}

/-- The general code estimate uses the rank of H, even if the displayed
matrix has dependent rows. The comparison record exposes exactly that many
coordinates under all the same prices and observations. -/
theorem code_N3 [Fintype ρ] (W : Workflow (Fin r) ρ 1)
    (N : Matrix κ (Fin r) (ZMod 2)) {s : Set (Fin r)}
    (hs : rowSpace N = coordinateSpace s) (hk : Fintype.card s = W.M.rank)
    (hp : W.Matched) (hr : W.Regime) (ht : (Recode.replace W N).Regime)
    (hd : 1 ≤ d) (hD : distanceAtLeast W.M d) :
    let S := classes W
    let T := classes (Recode.replace W N)
    tau 0 (LinearMap.ker W.M.mulVecLin : Set (Fin r → ZMod 2)) ≤ (r:ℝ)/d ∧
    S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
    (∃ g ∈ (Limited.product W).linear, S.lin ≤ worst g ∧
      worst g ≤ D2.feeConstant * W.γ * (W.M.rank + (r:ℝ)/d)) ∧
    small * W.γ * ((r - W.M.rank : ℕ):ℝ) ≤ T.ad ∧ T.ad ≤ T.pre ∧ T.pre ≤ T.lin := by
  intro S T
  let V := Recode.replace W N
  obtain ⟨hτ,_,hc⟩ := code_geometry hd hD
  obtain ⟨_,g,hg,hg'⟩ := Limited.bounded_main W hp hr
  have hs' := theorem_31 W hp hr
  have ht' := theorem_31 V hp ht
  have hw := coordinate_floor V hs
  rw [hk] at hw
  refine ⟨hτ,hs'.1.2.1,hs'.2.2,⟨g,hg,?_,?_⟩,?_,ht'.1.2.1,ht'.2.2⟩
  · have hm : g ∈ S.linear := (Limited.forget W _).2.2 hg
    refine Fees.upper (a := small * W.γ * W.psi) ?_ hm
    intro f hf
    exact ((presented W).linear _ hf).some.common_lower hp.1 hr
  · exact hg'.trans (mul_le_mul_of_nonneg_left ((OneBlock.psi W.M W.stage).le.trans hc)
      (mul_nonneg large_pos.le W.γpos.le))
  · exact (mul_le_mul_of_nonneg_left hw (mul_nonneg small_pos.le W.γpos.le)).trans ht'.1.1

end
end PaperMath.Bridge
