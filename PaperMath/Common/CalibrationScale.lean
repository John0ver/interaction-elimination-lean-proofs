module

public import PaperMath.Common.CalibrationJob

/-! F.1, F.3–F.5. Sizes and ceiling estimates for the example
with a one-bit first stage and coordinate revelation thereafter. -/
@[expose] public section
namespace PaperMath.Calibration.Reveal
noncomputable section
open FixedLesson
variable {m r : ℕ}

def s (r : ℕ) := Nat.ceil (residualScale r)
def h (r : ℕ) := r - s r

theorem log_bound (hr : 64 ≤ r) : Real.logb 2 ((r:ℝ)+1) ≤ (r:ℝ)/8 := by
  have h64 : (64:ℝ) ≤ r := by exact_mod_cast hr
  have hl := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < ((r:ℝ)+1) / 2^6 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at hl
  norm_num at hl
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb,div_le_iff₀ hp]
  linarith only [hl,h64,mul_nonneg (show 0 ≤ (r:ℝ)/8-6 by linarith)
    (sub_nonneg.mpr two_thirds_lt_log_two.le)]

theorem ceil_bounds (hr : 1 ≤ r) :
    1 ≤ s r ∧ residualScale r ≤ (s r:ℝ) ∧ (s r:ℝ) ≤ 2 * residualScale r := by
  have ht : residualScale r ≤ (s r:ℝ) := Nat.le_ceil _
  have h1 := (u_bounds hr).1
  refine ⟨by exact_mod_cast h1.trans ht,ht,?_⟩
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le.trans (by linarith)

theorem half (hr : 64 ≤ r) : 2 * s r ≤ r ∧ r ≤ 2 * h r ∧ r - h r = s r := by
  have ht : residualScale r ≤ (r:ℝ)/Real.sqrt 8 := by
    rw [residualScale,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left (log_bound hr) (Nat.cast_nonneg (α := ℝ) r)]
  have hx : (r:ℝ)/Real.sqrt 8 ≤ 3*(r:ℝ)/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h8 : 8/3 ≤ Real.sqrt 8 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) r)]
  have hc : (s r:ℝ) < residualScale r + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h64 : (64:ℝ) ≤ r := by exact_mod_cast hr
  have hh : 2 * s r ≤ r := by exact_mod_cast (show 2 * (s r:ℝ) ≤ r by linarith)
  unfold h
  omega

theorem appendix_F4 (m : ℕ) (hr : 64 ≤ r) :
    (s r:ℝ) ≤ H r / Real.log 2 + 1 ∧ H r / Real.log 2 + 1 ≤ 2 * H r ∧
    (1 + (m:ℝ)*s r) + RankSums.Lambda (stageWidth (stage (m := m) (r := r))) ≤
      3 * Λ m r := by
  have h1 := H_large (show 16 ≤ r by omega)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx := (u_bounds (show 1 ≤ r by omega)).2
  have ht : (s r:ℝ) ≤ H r / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ residualScale r from Real.sqrt_nonneg _)).le.trans
      (add_le_add_left hx _)
  have hu : H r / Real.log 2 + 1 ≤ 2 * H r := by
    rw [← le_sub_iff_add_le,div_le_iff₀ h2]
    linarith only [h1,mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
      (show 0 ≤ 2 * H r - 1 by linarith)]
  refine ⟨ht,hu,?_⟩
  rw [scale,BCH.scale,mul_assoc,expand]
  change (1 + (m:ℝ)*s r) + (Real.log 2 + (m:ℝ)*H r) ≤ _
  linarith only [h1,Real.log_two_lt_d9,mul_le_mul_of_nonneg_left (ht.trans hu)
    (Nat.cast_nonneg m)]

theorem appendix_F5 (m : ℕ) (hr : 1 ≤ r) :
    1 + (m:ℝ) * s r ≤ 2 * (1 + m * residualScale r) ∧
    1 + (m:ℝ) * residualScale r ≤ 1 + (m:ℝ) * s r := by
  obtain ⟨_,ha,hb⟩ := ceil_bounds hr
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)],
    add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m))⟩

end
end PaperMath.Calibration.Reveal
