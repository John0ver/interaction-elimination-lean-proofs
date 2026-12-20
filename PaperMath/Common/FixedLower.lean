module

public import PaperMath.Common.FixedScale

/-! F.27 and F.31. All linear-policy lower bounds below use just the
lower price inequality and logarithmic whole-chain reliability. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open Observation FixedLesson LinearStageExecution
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
    {f : Profile ι} {b : Bool}

theorem LinearPresentation.appendix_F31 (T : W.LinearPresentation f b)
    (hp : W.γ/2 ≤ W.w * W.L) (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    W.γ / (4 * Real.log 7) * W.psi ≤ worst f := by
  let _ := T.finite
  have hm := T.C.appendix_E6 T.S T.label T.code W.large W.wpos W.γpos T.budget
    W.δpos hL T.reliable
  have h7 : 1/2 < Real.log 7 := by
    linarith [two_thirds_lt_log_two,Real.log_le_log (by norm_num : (0:ℝ)<2)
      (by norm_num : (2:ℝ)≤7)]
  have hg := W.γpos
  have hc : W.γ / (4 * Real.log 7) ≤ W.γ / 2 := by
    apply div_le_div_of_nonneg_left hg.le (by norm_num)
    linarith
  have ht : W.γ / (4 * Real.log 7) ≤ W.w * W.L / (2 * Real.log 7) := by
    have h7' : 0 < Real.log 7 := by linarith
    field_simp
    linarith
  have hgeo := workflowG_le_rank_residual T.X.M T.S T.X.stage T.legal
  rw [T.matrix_eq,T.stage_eq] at hgeo
  rw [T.stage_eq] at hm
  apply le_trans _ hm
  apply (mul_le_mul_of_nonneg_left hgeo (show 0 ≤ W.γ/(4 * Real.log 7) by
    have : 0 < Real.log 7 := by linarith
    positivity)).trans
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg T.S.rank)).trans_eq (by ring))
    (mul_le_mul_of_nonneg_right ht (workflowTker_nonneg _ _))

theorem LinearPresentation.U_lower (T : W.LinearPresentation f b)
    (hp : W.γ/2 ≤ W.w * W.L) (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    W.γ * U W.stage / 1024 ≤ worst f := by
  let _ := T.finite
  have h := T.C.appendix_E1_lower T.S T.legal T.label T.code W.large W.wpos W.γpos
    T.budget W.δpos hp hL T.reliable
  rw [T.matrix_eq,T.stage_eq] at h
  linarith only [h,mul_le_mul_of_nonneg_left (packing_sum W.M W.stage) W.γpos.le]

theorem appendix_F27 (hp : W.γ/2 ≤ W.w * W.L)
    (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (S : Classes ι) (hs : W.Presented S) (hne : S.linear.Nonempty) :
    W.γ * U W.stage / 1024 ≤ S.lin := by
  apply lower hne
  intro f hf
  obtain ⟨T⟩ := hs.linear f hf
  exact T.U_lower hp hL

end
end PaperMath.Fees.Workflow
