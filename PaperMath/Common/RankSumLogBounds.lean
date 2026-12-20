module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace PaperMath

/-- The logarithmic estimate used when summing the blockwise geometric bounds. -/
theorem log_one_add_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log (x + 1) ≤ Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hy := Real.sqrt_nonneg x
  have hs := Real.sq_sqrt hx0
  have ht := Real.sum_le_exp_of_nonneg hy 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  apply (Real.log_le_iff_le_exp (by linarith : 0 < x + 1)).mpr
  nlinarith [mul_nonneg hy (sq_nonneg (Real.sqrt x - (3 : ℝ) / 2))]

/-- A rational lower bound on the natural logarithm of two. -/
theorem two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

end PaperMath
