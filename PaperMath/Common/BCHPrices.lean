module

public import PaperMath.Common.BCHRank

/-! F.34–35, F.42–43 and F.45. All scales use the natural logarithm
except for the integral choice of the binary check length. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open scoped Classical
variable {m r : ℕ}

def root (r : ℕ) := Nat.ceil (Real.sqrt (r:ℝ))
def budget (m r : ℕ) := 32 * m * root r * ell r
def risk (m r : ℕ) : ℝ := 1 / 2 ^ budget m r
def price (m r : ℕ) : ℝ := 1 / budget m r
def L (m r : ℕ) := Real.log (1 / risk m r)
def scale (m r : ℕ) := (m:ℝ) * Real.sqrt r * Real.log ((r:ℝ)+1)
def acq (m r : ℕ) := (m:ℝ) * ((r:ℝ) * Real.log ((r:ℝ)+1))

theorem inputs (m r : ℕ) :
    risk m r = ((1 / 2 ^ budget m r : ℚ) : ℝ) ∧
    price m r = ((1 / budget m r : ℚ) : ℝ) := by
  simp [price,risk]

theorem risk_pos (m r : ℕ) : 0 < risk m r := by unfold risk; positivity

theorem one_le_root (hr : 1 ≤ r) : 1 ≤ root r := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact_mod_cast (Real.one_le_sqrt.mpr h).trans (Nat.le_ceil (Real.sqrt (r:ℝ)))

theorem budget_pos (hm : 1 ≤ m) (hr : 1 ≤ r) : 0 < budget m r := by
  have ha := one_le_root hr
  have hb := ell_pos hr
  unfold budget
  positivity

theorem price_pos (hm : 1 ≤ m) (hr : 1 ≤ r) : 0 < price m r :=
  div_pos zero_lt_one (Nat.cast_pos.mpr (budget_pos hm hr))

theorem L_eq (m r : ℕ) : L m r = budget m r * Real.log 2 := by
  rw [L, risk,one_div_one_div,Real.log_pow]

theorem price_eq (hm : 1 ≤ m) (hr : 1 ≤ r) : price m r * L m r = Real.log 2 := by
  have hp := budget_pos hm hr
  rw [price,L_eq]
  field_simp

theorem matched (hm : 1 ≤ m) (hr : 1 ≤ r) :
    1/2 ≤ price m r * L m r ∧ price m r * L m r ≤ 2 := by
  rw [price_eq hm hr]
  constructor <;> linarith [two_thirds_lt_log_two,Real.log_two_lt_d9]

theorem scale_nonneg (m r : ℕ) : 0 ≤ scale m r :=
  mul_nonneg (by positivity) (Real.log_nonneg (by simp))

theorem scale_pos (hm : 1 ≤ m) (hr : 1 ≤ r) : 0 < scale m r := by
  apply mul_pos (by positivity)
  exact Real.log_pos (lt_add_of_pos_left _ (Nat.cast_pos.mpr hr))

theorem appendix_F42 (m : ℕ) (hr : 1 ≤ r) :
    32 * scale m r ≤ L m r ∧ L m r ≤ 128 * scale m r := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : Real.sqrt (r:ℝ) ≤ root r := Nat.le_ceil _
  have ha' : (root r:ℝ) ≤ 2 * Real.sqrt r := by
    have hx : (1:ℝ) ≤ r := by exact_mod_cast hr
    unfold root
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (r:ℝ)),Real.one_le_sqrt.mpr hx]
  have he : Real.log ((r:ℝ)+1) ≤ (ell r:ℝ)*Real.log 2 := by
    rw [ell_eq,← div_le_iff₀ h2]
    exact Nat.le_ceil (Real.logb 2 ((r:ℝ)+1))
  have he' : (ell r:ℝ)*Real.log 2 ≤ 2*Real.log ((r:ℝ)+1) := by
    have h := ceil_logb_two_le_double hr
    rw [Real.logb,← mul_div_assoc,le_div_iff₀ h2] at h
    rwa [ell_eq]
  have hn : 0 ≤ Real.log ((r:ℝ)+1) := Real.log_nonneg (by simp)
  have h := mul_le_mul ha he hn (Nat.cast_nonneg _)
  have h' := mul_le_mul ha' he' (by positivity) (by positivity)
  rw [L_eq,budget,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,scale]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg m)]

theorem log_total (hm : 1 ≤ m) (hr : 1 ≤ r) :
    Real.log (((m*r:ℕ):ℝ)+1) ≤ scale m r := by
  have hl : ((m*r:ℕ):ℝ)+1 ≤ ((r:ℝ)+1)^m := by
    rw [Nat.cast_mul,add_comm,add_comm (r:ℝ)]
    exact one_add_mul_le_pow (by linarith [Nat.cast_nonneg (α := ℝ) r]) _
  have ht := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at ht
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact ht.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr h))
    (Real.log_nonneg (by simp)))

theorem large_log (hm : 1 ≤ m) (hr : 1 ≤ r) :
    32 * Real.log (((m*r:ℕ):ℝ)+1) ≤ L m r := by
  linarith only [log_total hm hr,(appendix_F42 m hr).1]

theorem log_bound (hm : 1 ≤ m) (hr : 1 ≤ r) :
    Real.log (((m*r:ℕ):ℝ)+1) ≤ L m r := by
  linarith only [log_total hm hr,(appendix_F42 m hr).1,scale_nonneg m r]

theorem small_risk (hm : 1 ≤ m) (hr : 1 ≤ r) : risk m r ≤ 1/8 := by
  have hmr : (1:ℝ) ≤ ((m*r:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ m*r from hm.trans (Nat.le_mul_of_pos_right _ hr))
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (by linarith : (2:ℝ) ≤ ((m*r:ℕ):ℝ)+1)
  have hu : Real.log 8 ≤ L m r := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num,Real.log_pow]
    norm_num
    linarith [large_log hm hr,two_thirds_lt_log_two]
  have hp := risk_pos m r
  have hf := (Real.log_le_log_iff (by norm_num) (by positivity)).mp
    (show Real.log 8 ≤ Real.log (1/risk m r) from hu)
  rw [le_div_iff₀ hp] at hf
  linarith

theorem acq_eq (m r : ℕ) : acq m r = scale m r * Real.sqrt r := by
  unfold acq scale
  have h := Real.sq_sqrt (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
  linear_combination -(m:ℝ) * Real.log ((r:ℝ)+1) * h

theorem appendix_F43 (hm : 1 ≤ m) (hr : 1 ≤ r) {φ : ℝ}
    (hφ : (m:ℝ) * Real.sqrt r / 4 ≤ φ) :
    acq m r / (16 * φ) ≤ Real.sqrt r * Real.log ((r:ℝ)+1) / 4 ∧
      Real.sqrt r * Real.log ((r:ℝ)+1) / 4 ≤ scale m r / 4 ∧
      scale m r / 4 ≤ L m r := by
  have h0 : 0 < φ := lt_of_lt_of_le (by positivity) hφ
  have hn : 0 ≤ Real.log ((r:ℝ)+1) := Real.log_nonneg (by simp)
  have hs := Real.sqrt_nonneg (r:ℝ)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨?_,?_,by linarith [(appendix_F42 m hr).1,scale_nonneg m r]⟩
  · rw [acq_eq,div_le_iff₀ (by positivity),scale]
    linarith only [mul_le_mul_of_nonneg_right hφ (mul_nonneg hs hn)]
  · unfold scale
    linarith only [mul_le_mul_of_nonneg_right hm' (mul_nonneg hs hn)]

theorem appendix_F45 (hm : 1 ≤ m) (hr : 1 ≤ r) :
    price m r * acq m r ≤ Real.log 2 / 32 * Real.sqrt r := by
  have h := mul_le_mul_of_nonneg_left (appendix_F42 m hr).1 (price_pos hm hr).le
  rw [price_eq hm hr] at h
  rw [acq_eq]
  linarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (r:ℝ))]

end
end PaperMath.BCH
