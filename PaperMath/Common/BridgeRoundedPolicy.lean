module

public import PaperMath.Common.BridgeRoundedStage

/-! F.7. The rounded cells are the source of the labels in a single actual policy with simultaneous guarantees. -/
@[expose] public section
namespace PaperMath.Bridge.Rounded
noncomputable section
open scoped Classical
open Fees GeometricStageExecution
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

abbrev Message := Codec.Labels (fun j => (lessons W j).bits)

/-- A single policy sends the rounded labels, then attains the error,
pathwise cap, and fee bounds on those same trials. -/
theorem nonlinear (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hp : W.w * W.L ≤ 2 * W.γ) (ha : proposal W ≤ 16 * W.L * W.phi) :
    ∃ P : Strategy W (Message W),
      P.width = ∑ j, (lessons W j).bits ∧
      (∀ t j, P.encode t j = (lessons W j).encode t) ∧
      P.Safe ∧ P.Capped (allowance W) ∧
      P.fees ∈ (Limited.product W).initial ∧
      worst P.fees ≤ D2.feeConstant * W.γ * W.phi := by
  obtain ⟨P,hw,he,hc,hr,hf⟩ := (geometricCells W (lessons W)).bounded hL
  have hmem := (Limited.mono W (Limited.product_bound W hL)).1
    (Limited.initial P hr hc)
  refine ⟨P,hw,?_,hr,hc,hmem,(worst_le _).mpr fun x b => ?_⟩
  · intro t j
    rw [he]
    rfl
  · have ht : 1 ≤ W.phi := D2.one_le_workflowPhi W.M W.stage W.nonempty (count W).1
    apply (hf x b).trans
    apply le_trans _ (scalar W ht hp ha)
    apply add_le_add (mul_le_mul_of_nonneg_left (length W) W.γpos.le)
    apply mul_le_mul_of_nonneg_left _ W.wpos.le
    change (∑ j, Bound W.M W.stage W.δ j) ≤ _
    rw [D2.sum_stage_bounds _ _ _ (by have := W.large; omega)]
    exact le_rfl

theorem wide (hp : W.Matched) (hr : W.Regime)
    (hk : ¬ ∀ j, stageWidth W.stage j ≤ 4) :
    ∃ P : Strategy W (Message W),
      (∀ t j, P.encode t j = (lessons W j).encode t) ∧
      P.Safe ∧ P.fees ∈ (Limited.product W).initial ∧
      worst P.fees ≤ D2.feeConstant * W.γ * W.phi := by
  have hL := Observation.regime_log_bound hr
  have ha : proposal W ≤ 16 * W.L * W.phi := by
    rcases hr with h | h
    · exact False.elim (hk h.1)
    have ht : 1 ≤ W.phi := D2.one_le_workflowPhi W.M W.stage W.nonempty (count W).1
    have hh := (div_le_iff₀ (by linarith : 0 < 16 * W.phi)).mp ((le_max_right _ _).trans h.1)
    change RankSums.P (stageWidth W.stage) ≤ W.L * (16 * W.phi) at hh
    unfold proposal
    linarith only [hh]
  obtain ⟨P,_,he,hs,_,hm,hf⟩ := nonlinear W hL hp.2 ha
  exact ⟨P,he,hs,hm,hf⟩

end
end PaperMath.Bridge.Rounded
