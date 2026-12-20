module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PaperMath.Common.BCHCoordinate

/-! F.39. Positivity of the derivative and the endpoint at 256. -/
@[expose] public section
namespace PaperMath.BCH.LogGap
noncomputable section
open scoped Classical


def gap (x : ℝ) : ℝ := x / 16 - Real.logb 2 x - 2

theorem derivative {x : ℝ} (hx : 256 ≤ x) :
    HasDerivAt gap (1 / 16 - 1 / (x * Real.log 2)) x ∧ 0 < 1 / 16 - 1 / (x * Real.log 2) := by
  have hp : 0 < x := by linarith
  constructor
  · rw [show (1:ℝ) / (x * Real.log 2) = x⁻¹ / Real.log 2 by ring]
    exact (((hasDerivAt_id' x).div_const 16).sub
      ((Real.hasDerivAt_log hp.ne').div_const (Real.log 2))).sub_const 2
  · have h : 16 < x * Real.log 2 := by
      linarith [mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le hp.le]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) h)

theorem increasing : StrictMonoOn gap (Set.Ici 256) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ hx => (derivative hx).1.continuousAt.continuousWithinAt
  intro x hx
  obtain ⟨h,hp⟩ := derivative (x := x) (interior_subset hx)
  rwa [h.deriv]

theorem boundary : gap 256 = 6 := by
  have hp : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hl : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256:ℝ) = 2^(8:ℕ) by norm_num,Real.log_pow]
    norm_num
  rw [gap,Real.logb,hl,mul_div_cancel_right₀ _ hp]
  norm_num

theorem appendix_F39_real {x : ℝ} (hx : 256 ≤ x) : Real.logb 2 x + 2 ≤ x / 16 := by
  have h := increasing.monotoneOn (show (256:ℝ) ∈ Set.Ici 256 from le_rfl) hx hx
  rw [boundary,gap] at h
  linarith

end
end PaperMath.BCH.LogGap
