module

public import PaperMath.Common.BinaryPrice
public import PaperMath.Common.FixedParameters

/-! O.1. Apply the binary comparison to the stated workflow at its original target error. Split the residual condition only in the geometric branch. -/
@[expose] public section
namespace PaperMath.Design.OneBit
noncomputable section
open scoped Classical
open Fees Observation


variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

theorem obligations (h : W.Regime) :
    Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L ∧
    W.proposal ≤ 16 * W.L * W.phi ∧
    (((∀ j, stageWidth W.stage j ≤ 4) ∧
         8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) ∨
      W.phi/4 ≤ W.residual ∨ W.phi/2 < W.L) :=
  ⟨regime_log_bound h,W.regime_proposal h,h.imp_right (fun g => residual_split g.2)⟩

theorem geometric (h : GeometricConfidenceBranch (Fintype.card ι) W.phi
    W.proposal W.residual W.L) (hT : W.residual < W.phi/4) :
    W.phi/2 < W.L := (residual_split h.2).resolve_left (not_le.mpr hT)

theorem workflow_comparison (h : W.Regime) (hw : W.Matched) (i : ι) :
    7 * W.γ / (32 * Real.log 7) ≤ W.w * (optimum (W.p i) W.δ).toReal ∧
    W.w * (optimum (W.p i) W.δ).toReal ≤ 200 * W.γ := by
  have h₁ : (8:ℝ) ≤ Fintype.card ι + (1:ℝ) := by
    have h₂ : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast W.large
    linarith
  have hL : Real.log 8 ≤ W.L :=
    (Real.log_le_log (by norm_num) h₁).trans (obligations W h).1
  have hδ : Real.exp (-W.L) = W.δ := by
    simp only [Workflow.L,one_div,Real.log_inv,neg_neg,Real.exp_log W.δpos]
  simpa only [hδ] using matched (W.noise i) hL W.wpos hw

end
end PaperMath.Design.OneBit
