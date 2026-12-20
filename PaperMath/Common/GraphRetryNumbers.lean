module

public import PaperMath.Common.GraphAttempts

/-! L.35. Least positive retry count and the two dyadic comparisons used to bound erroneous acceptance. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
open Correction
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {δ : ℝ}

theorem equation_L35 (hr : 16 ≤ r) (hd : 0 < δ) (he : δ ≤ 1/8) :
    height δ = precision δ + 4 ∧ (height δ:ℝ) ≤ 4*Real.log (1/δ) ∧
    IsLeast {j : ℕ | 0 < j ∧ r^3 ≤ 3^j} (retries r) := by
  have ha : retries r = Nat.clog 3 (r^3) := by
    rw [retries,show (r:ℝ)^3 = ((r^3:ℕ):ℝ) by simp,
      show (3:ℝ) = ((3:ℕ):ℝ) by rfl,Real.natCeil_logb_natCast]
  rw [ha]
  refine ⟨height_eq hd he,(appendix_J6 hd he).2.1,⟨⟨?_,Nat.le_pow_clog (by decide) _⟩,?_⟩⟩
  · have hh := Nat.le_pow_clog (by decide : 1 < 3) (r^3)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at hh
    have ht := Nat.pow_le_pow_left hr 3
    omega
  · intro j hj
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hj.2

theorem verifier_dyadic (hd : 0 < δ) (he : δ ≤ 1/8) :
    Real.exp (-(height δ:ℝ)) ≤ 1/(2:ℝ)^height δ ∧
    1/(2:ℝ)^height δ ≤ δ/16 := by
  have ht : (2:ℝ) ≤ Real.exp 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith [Real.log_two_lt_d9])
  have hq : 1/δ ≤ (2:ℝ)^precision δ := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp (Nat.le_ceil _)
  constructor
  · rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have ha := pow_le_pow_left₀ (by norm_num) ht (height δ)
    rwa [← Real.exp_nat_mul,mul_one] at ha
  · rw [height_eq hd he,pow_add,div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hd] at hq
    linarith

end
end PaperMath.Graph
