module

public import PaperMath.Common.ConfidenceScale
public import PaperMath.Common.AdviceFee

/-! Quantitative consequences of H.23 for full knowledge. The absolute
threshold in R is uniform in the protocol, its tapes and the BSC rates. -/
@[expose] public section
namespace PaperMath.Acquisition
noncomputable section
open Filter Topology Advice
variable {D L c n : ℝ} {R : ℕ}

def Thin (R : ℕ) (D : ℝ) :=
  (32*(D+1))^2 * 24 * Real.log ((R:ℝ)+1) ≤ Real.sqrt R

theorem thin_eventually (D : ℝ) : ∀ᶠ R in atTop, Thin R D := by
  have h := BCH.log_limit.const_mul ((32*(D+1))^2 * 24)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with R hh hr
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hh
  exact hh.le

theorem quarter_log (hr : 16 ≤ R) (hs : Thin R D)
    (hc : 0 ≤ c) (hb : c ≤ D * F R) :
    Real.log R / 4 ≤ Real.log ((R:ℝ) / (32*(c+1))) := by
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha := (geometry (show 1 ≤ R by omega)).1
  have h1 : 32*(c+1) ≤ 32*(D+1)*F R := by linarith only [hb,ha]
  have h2 : (32*(c+1))^2 ≤ R * Real.sqrt R := by
    apply le_trans (pow_le_pow_left₀ (by positivity) h1 2)
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left (square (show 1 ≤ R by omega)).le
      (sq_nonneg (32*(D+1))))
    unfold Thin at hs
    linarith only [mul_le_mul_of_nonneg_left hs hR.le]
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow,Real.log_mul hR.ne' (by positivity),Real.log_sqrt hR.le] at h
  push_cast at h
  rw [Real.log_div hR.ne' (by positivity)]
  linarith

theorem force_product (hr : 16 ≤ R) (hs : Thin R D)
    (hc : 0 ≤ c) (hb : c ≤ D * F R) (hn : n ≤ 2 * D * L * F R)
    (ht : target R c ≤ 16*n+1) :
    R * Real.log R ≤ 256 * Real.log 7 * D * (L * F R) := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hq := quarter_log hr hs hc hb
  have h : (R:ℝ)/Real.log 7 * (Real.log R / 4) ≤ 16*n+1 :=
    (mul_le_mul_of_nonneg_left (hq.trans (le_max_left _ _)) (by positivity)).trans ht
  rw [div_mul_eq_mul_div,div_le_iff₀ h7] at h
  have hR : (16:ℝ) ≤ R := by exact_mod_cast hr
  have h2 : 8*Real.log 7 ≤ R * Real.log R := by
    have hl := (logs hr).1
    nlinarith [BSC.log_seven_lt_two]
  linarith only [h,h2,mul_le_mul_of_nonneg_right hn h7.le]

theorem force_scale (hr : 16 ≤ R) (hs : Thin R D)
    (hc : 0 ≤ c) (hb : c ≤ D * F R) (hn : n ≤ 2 * D * L * F R)
    (ht : target R c ≤ 16*n+1) :
    T R ≤ 512 * Real.log 7 * D * L := by
  have h := force_product hr hs hc hb hn ht
  rw [T,div_le_iff₀ (F_pos (by omega))]
  linarith only [h,mul_le_mul_of_nonneg_left (logs hr).2.2 (Nat.cast_nonneg (α := ℝ) R)]

end
end PaperMath.Acquisition
