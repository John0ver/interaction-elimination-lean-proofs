module

public import PaperMath.Common.CompleteLinear

/-! Derivatives used on the original intervals in J.31 and J.35. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open scoped Classical


def gap (x : ℝ) := Real.sqrt (2*x) - 2 - Real.log (x+1)

theorem gap_derivative {x : ℝ} (hx : 16 ≤ x) :
    HasDerivAt gap (1 / Real.sqrt (2*x) - 1 / (x+1)) x ∧
    0 < 1 / Real.sqrt (2*x) - 1 / (x+1) := by
  have hp : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr (show (0:ℝ) < 2*x by positivity)
  have h₁ := (((hasDerivAt_id' x).const_mul (2:ℝ)).sqrt
    (by dsimp; positivity)).sub_const 2
  have h₂ := ((hasDerivAt_id' x).add_const 1).log (by dsimp; positivity)
  refine ⟨(h₁.sub h₂).congr_deriv ?_,sub_pos.mpr (one_div_lt_one_div_of_lt hs ?_)⟩
  · field_simp
  · nlinarith [Real.sq_sqrt (show 0 ≤ 2*x by positivity),sq_nonneg x]

theorem gap_at_sixteen : 0 < gap 16 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (16+1)/16)
  rw [Real.log_div (by norm_num) (by norm_num), show (16:ℝ) = 2^4 by norm_num,
    Real.log_pow,Nat.cast_ofNat] at h
  have hs : (5:ℝ) < Real.sqrt (2*16) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2*16),Real.sqrt_nonneg (2*16)]
  norm_num only [show (2:ℝ)^4=16 by norm_num] at h
  unfold gap
  rw [show (16:ℝ)+1=17 by norm_num]
  linarith [Real.log_two_lt_d9]

theorem appendix_J31_strict {x : ℝ} (hx : 16 ≤ x) :
    Real.log (x+1) < Real.sqrt (2*x) - 2 := by
  have hm : StrictMonoOn gap (Set.Ici 16) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun y hy => (gap_derivative hy).1.continuousAt.continuousWithinAt
    · intro y hy
      have h := gap_derivative (show 16 ≤ y from interior_subset hy)
      rw [h.1.deriv]
      exact h.2
  exact sub_pos.mp (gap_at_sixteen.trans_le (hm.monotoneOn (Set.self_mem_Ici) hx hx))

def difference (z : ℝ) := z^2 - 1 - z * Real.log z

theorem difference_derivative {z : ℝ} (hz : 1 ≤ z) :
    HasDerivAt difference (2*z-Real.log z-1) z ∧ z ≤ 2*z-Real.log z-1 := by
  have hp : 0 < z := by linarith
  have h := (((hasDerivAt_id' z).pow 2).sub_const 1).sub
    ((hasDerivAt_id' z).mul (Real.hasDerivAt_log hp.ne'))
  refine ⟨h.congr_deriv ?_,by linarith [Real.log_le_sub_one_of_pos hp]⟩
  simp [hp.ne']
  ring

theorem z_log_bound {z : ℝ} (hz : 1 ≤ z) : z * Real.log z ≤ z^2 - 1 := by
  have hm : StrictMonoOn difference (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx => (difference_derivative hx).1.continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 1 ≤ x := interior_subset hx
      have h := difference_derivative hx'
      rw [h.1.deriv]
      exact lt_of_lt_of_le (by linarith) h.2
  have h := hm.monotoneOn Set.self_mem_Ici hz hz
  rw [show difference 1 = 0 by simp [difference]] at h
  exact sub_nonneg.mp h

theorem appendix_J35_sqrt {L : ℝ} (hL : 0 ≤ L) :
    Real.log (L+1) * Real.sqrt (L+1) ≤ 2*L := by
  have hs := Real.sq_sqrt (show 0 ≤ L+1 by positivity)
  have hz : 1 ≤ Real.sqrt (L+1) := by nlinarith [Real.sqrt_nonneg (L+1)]
  have h := z_log_bound hz
  rw [Real.log_sqrt (by positivity)] at h
  linarith

end
end PaperMath.Complete
