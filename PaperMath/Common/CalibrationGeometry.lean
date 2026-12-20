module

public import PaperMath.Common.CalibrationRecords
public import PaperMath.Common.BCHPrices

/-! Exact geometric and acquisition quantities with the initial
calibration bit. Its knowledge is zero in a one-dimensional space. -/
@[expose] public section
namespace PaperMath.Calibration
noncomputable section
open FixedLesson LinearStageExecution
open scoped Classical
variable {r m h : ℕ}

theorem batch_sum (f : Fin (m+1) → ℝ) (u v : ℝ)
    (h0 : f 0 = u) (hs : ∀ j : Fin m, f j.succ = v) :
    ∑ j, f j = u + (m:ℝ)*v := by
  rw [Fin.sum_univ_succ,h0]
  congr 1
  exact (Finset.sum_congr rfl (fun j _ => hs j)).trans (by simp)

theorem first_card : Fintype.card (Block r (0 : Fin (m+1))) = 1 := first_width

theorem acq (m r : ℕ) :
    RankSums.P (stageWidth (stage (m := m) (r := r))) =
      Real.log 2 + BCH.acq m r := by
  apply batch_sum
  · rw [first_width]; norm_num
  · intro j; rw [width]

theorem scale (m r : ℕ) :
    RankSums.Lambda (stageWidth (stage (m := m) (r := r))) =
      Real.log 2 + BCH.scale m r := by
  unfold BCH.scale
  rw [mul_assoc]
  apply batch_sum
  · rw [first_width]; norm_num
  · intro j; rw [width]

theorem scale_one : residualScale 1 = 1 := by
  norm_num [residualScale,Real.logb,show Real.log 2 ≠ 0 from (Real.log_pos (by norm_num)).ne']

theorem residual_sum (m r : ℕ) :
    U (stage (m := m) (r := r)) = 1 + (m:ℝ) * residualScale r := by
  apply batch_sum
  · rw [first_width,scale_one]
  · intro j; rw [width]

variable (H : Matrix (Fin h) (Fin r) (ZMod 2)) (P : Mask m r h)
    (a : Coeff m h) (hi : LinearIndependent (ZMod 2) H.row)
include hi

theorem nullity : Fintype.card (Pos m r) - (records H P a).rank = 1 + m * (r-h) := by
  have hh : h ≤ r := by
    simpa only [hi.rank_matrix,Fintype.card_fin] using H.rank_le_card_width
  rw [card,rank H P a hi,Nat.mul_sub]
  have := Nat.mul_le_mul_left m hh
  omega

theorem phi : workflowPhi (records H P a) stage = 1 + (m:ℝ)*geometricF (rowSpace H) := by
  apply batch_sum
  · rw [knowledge H P a hi,zero_space,geometricF_bot,first_card,Nat.cast_one]
  · intro j
    rw [knowledge H P a hi,succ_space,reindex,geometricF_coordinateEquiv]

theorem psi : workflowG (records H P a) stage = 1 + (m:ℝ)*geometricG (rowSpace H) := by
  apply batch_sum
  · rw [knowledge H P a hi,zero_space,geometricG_bot,first_card,Nat.cast_one]
  · intro j
    rw [knowledge H P a hi,succ_space,reindex,geometricG_coordinateEquiv]

omit hi in
theorem residual_reindex (j : Fin m) :
    tau 0 (orthogonal (rowSpace (current H j)) : Set (Block r j.succ → ZMod 2)) =
      Masked.residual H := by
  rw [reindex,orthogonal_coordinateEquiv]
  have h := tau_coordinateEquiv (coord r j).symm 0
    (orthogonal (rowSpace H) : Set (Fin r → ZMod 2))
  rw [map_zero] at h
  exact h

theorem residual : workflowTker (records H P a) stage = 1 + (m:ℝ)*Masked.residual H := by
  apply batch_sum
  · rw [knowledge H P a hi,zero_space,orthogonal_bot,Submodule.top_coe,
      tau_univ,first_card,Nat.cast_one]
  · intro j
    rw [knowledge H P a hi,succ_space]
    exact residual_reindex H j

end
end PaperMath.Calibration
