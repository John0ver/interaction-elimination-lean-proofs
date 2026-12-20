module

public import PaperMath.Common.BridgeLabelGeometry

/-! E.6. Combining rank, residual certificates and the uniform lower estimate, with explicit constant. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

open LinearStageExecution
variable {κ : Type*} [Fintype κ] (S : Matrix κ ι (ZMod 2)) (C : X.Ledger)
  {δ w γ K : ℝ}

abbrev residualCost (j : Fin m) :=
  tau 0 (residual X S j : Set ({i // (X.stage i).val = j.val} → ZMod 2))

omit [Fintype κ] in
theorem sum_cost : (∑ j, residualCost X S j) = workflowTker S X.stage := by
  unfold residualCost workflowTker
  simp only [residual_eq]

/-- All three inequalities of E.6, with c = 1/8. -/
theorem appendix_E6 (hrow : rowSpace S ≤ rowSpace X.M)
    (hl : X.LabelBits S) (D : InitialEncoding C S)
    (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hd : 0 < δ) (hprice : γ / 2 ≤ w * Real.log (1/δ))
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1/δ)) (hrisk : X.Reliable δ) :
    let a := γ * ((S.rank : ℝ) / 2) + w * Real.log (1/δ) / (2 * Real.log 7) *
      ∑ j, residualCost X S j
    let b := γ / 8 * ∑ j, ((Module.finrank (ZMod 2) (V X S j) : ℝ) + residualCost X S j)
    a ≤ K ∧ b ≤ a ∧ γ / 8 * workflowG X.M X.stage ≤ b := by
  dsimp only
  rw [Finset.sum_add_distrib,(appendix_E1 X S hrow).2,sum_cost]
  refine ⟨C.appendix_E6 S hl D hR hw hg hK hd hL hrisk,?_,
    mul_le_mul_of_nonneg_left (workflowG_le_rank_residual X.M S X.stage hrow) (by positivity)⟩
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have he : γ / 8 ≤ (w * Real.log (1/δ)) / (2 * Real.log 7) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hprice,mul_lt_mul_of_pos_left BSC.log_seven_lt_two hg]
  rw [mul_add]
  exact add_le_add (by nlinarith [show (0:ℝ) ≤ (S.rank:ℝ) from Nat.cast_nonneg _])
    (mul_le_mul_of_nonneg_right he (workflowTker_nonneg S X.stage))

end EqualLabels

end
end PaperMath.Bridge
