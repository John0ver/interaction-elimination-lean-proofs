module

public import PaperMath.Common.CompleteDerivatives

/-! J.34–J.36 in the variables y, y₀ and β used in the appendix. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open scoped Classical


def beta : ℝ := Real.log 7 / 8
def pivot (L : ℝ) := Real.log (L+1) / (2*L)

theorem beta_bounds : 0 < beta ∧ beta < 1 := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 7)
  unfold beta
  exact ⟨by positivity,by linarith [BSC.log_seven_lt_two]⟩

theorem normalize_J34 {r k L : ℝ} (hr : 0 < r) (hk : 0 < k)
    (h : r/Real.log 7 * max (Real.log (r/(288*k))) 0 ≤ 36*L*k) :
    let y := 288*k/r
    max (Real.log (1/y)) 0 ≤ beta*L*y := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  intro y
  have he : 1/y = r/(288*k) := by unfold y; field_simp
  rw [he]
  apply le_of_mul_le_mul_left _ (show 0 < r/Real.log 7 by positivity)
  apply h.trans_eq
  unfold beta y
  field_simp
  ring

theorem appendix_J35_pivot {L : ℝ} (hL : 0 < L) :
    0 < pivot L ∧ pivot L < 1/2 ∧
    pivot L * Real.exp (beta*L*pivot L) ≤ Real.log (L+1)*Real.sqrt (L+1)/(2*L) ∧
    Real.log (L+1)*Real.sqrt (L+1)/(2*L) ≤ 1 := by
  have hlog := Real.log_pos (show 1 < L+1 by linarith)
  have hy : 0 < pivot L := by unfold pivot; positivity
  refine ⟨hy,?_,?_,?_⟩
  · rw [pivot,div_lt_iff₀ (by positivity)]
    linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < L+1) (by linarith)]
  · have he : beta*L*pivot L ≤ Real.log (L+1)/2 := by
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right beta_bounds.2.le hL.le) hy.le).trans_eq
      unfold pivot
      field_simp
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hy.le).trans_eq
    rw [Real.exp_half,Real.exp_log (by positivity),pivot,div_mul_eq_mul_div]
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact appendix_J35_sqrt hL.le

theorem pivot_compare {L y : ℝ} (hL : 0 < L) (hy : 0 < y)
    (h : max (Real.log (1/y)) 0 ≤ beta*L*y) : pivot L ≤ y := by
  obtain ⟨hy₀,hhalf,hu,h₁⟩ := appendix_J35_pivot hL
  by_cases hlarge : 1 ≤ y
  · linarith
  have he : 1/y ≤ Real.exp (beta*L*y) :=
    (Real.log_le_iff_le_exp (by positivity)).mp ((le_max_left _ _).trans h)
  rw [div_le_iff₀ hy,mul_comm] at he
  by_contra! hlt
  have hd := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hlt.le (mul_nonneg beta_bounds.1.le hL.le))
  exact (not_lt_of_ge (hu.trans (h₁.trans he))) ((mul_lt_mul_of_pos_right
    hlt (Real.exp_pos _)).trans_le (mul_le_mul_of_nonneg_left hd hy₀.le))

theorem appendix_J36_normalized {r k L : ℝ} (hr : 0 < r) (hk : 0 < k) (hl : 0 < L)
    (h : r/Real.log 7 * max (Real.log (r/(288*k))) 0 ≤ 36*L*k) :
    r * Real.log (L+1) / L ≤ 576*k := by
  have hy := pivot_compare hl (by positivity : 0 < 288*k/r) (normalize_J34 hr hk h)
  rw [pivot,div_le_div_iff₀ (by positivity) hr] at hy
  rw [div_le_iff₀ hl]
  linarith

end
end PaperMath.Complete
