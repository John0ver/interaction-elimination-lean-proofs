module

public import PaperMath.Common.BridgeKBranches
public import PaperMath.Common.BridgeKPrices

/-! Proposition 4.5 with one common witness, including the actual fixed superposed labels, pointwise risk, sharp lower constant and the fee of the strategy using the chosen rational weights. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson LinearStageExecution


namespace ResidualLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

theorem proposition_45 (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hprice : 1/2 ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ 2)
    (hp : W.proposal ≤ 64 * W.L * (W.residual + W.uSum)) :
    let T := W.residual + W.uSum
    let K := (AllFees.cost W .linear).toReal
    (W.γ / 2048 * T ≤ W.γ / (4 * Real.log 7) * W.psi ∧
     W.γ / (4 * Real.log 7) * W.psi ≤ K) ∧
    ∃ (V : Spaces W.stage) (A : Weights W V) (D : LinearStageLessons.Data W.M W.stage V)
      (P : Strategy W (Rows W V → ZMod 2)),
      Prescribed A D P ∧ Taught W D P ∧
      LinearIndependent (ZMod 2) D.matrix.row ∧ rowSpace D.matrix ≤ rowSpace W.M ∧
      P.width = D.matrix.rank ∧
      (P.width:ℝ) + (∑ j, certificateMass (A.vector j)) ≤ W.residual + 3*W.uSum ∧
      P.Capped (Correction.hardCap (Fintype.card ι) W.L) ∧
      worst P.fees ≤ W.γ * P.width + W.w * ((2^34:ℝ) *
        (W.L * (∑ j, certificateMass (A.vector j)) + W.proposal + W.L / (Fintype.card ι:ℝ)^2)) ∧
      K ≤ worst P.fees ∧ worst P.fees ≤ constant * W.γ * T ∧
      worst P.fees ≤ 2048 * constant * K := by
  intro T K
  have hm := (AllFees.matched_iff W).mpr hprice
  obtain ⟨hl,hl',_⟩ := appendix_K14 W hL hm.1
  obtain ⟨V,⟨A⟩⟩ := choose_weights W
  obtain ⟨D⟩ := LinearStageLessons.exists_data W.M W.stage V A.legal
  obtain ⟨P,hP,hpre,hfee⟩ := raw A D hL
  obtain ⟨hi,hleg,_,hs⟩ := rank_sum A D
  have hrank := hP.2.1.trans D.matrix_rank.symm
  have ht : 0 ≤ W.residual := workflowTker_nonneg _ _
  have hu : 1 ≤ T := W.one_le_uSum.trans (le_add_of_nonneg_left ht)
  have hc : size V + mass V ≤ 4*T :=
    ((cost_split V).le.trans (W.residual_cost A.rational)).trans
      (by dsimp [T]; linarith [W.one_le_uSum])
  have hworst := hfee.trans (absorb (by have := W.large; omega) W.wpos.le W.γpos.le
    hm.2 hu (size_nonneg V) (mass_nonneg V) hc hp)
  have ha : W.γ / 8 * W.psi ≤ K := by
    rw [show K = (classes W).lin from (AllFees.finite W .linear).2]
    exact Fees.lower (AllFees.feasible W) fun f h =>
      W.access_linear_lower ⟨hL,hm,hp⟩ f false ((presented W).linear f h).some
  refine ⟨⟨hl,hl'⟩,V,A,D,P,hpre,hP,hi,hleg,hrank,?_,?_,?_,?_,hworst,
    W.approximation_47 hworst ha⟩
  · rw [hrank]; exact hs
  · exact fun b x z => (hP.capped b x z).trans (Limited.product_bound W hL)
  · rw [hP.2.1,sum_weights]
    exact hfee
  · rw [show K = (classes W).lin from (AllFees.finite W .linear).2]
    exact Fees.upper (a := 0) (fun _ h => AllFees.nonneg (W := W) (k := .linear) h)
      hP.member

end ResidualLesson

end
end PaperMath.Bridge
