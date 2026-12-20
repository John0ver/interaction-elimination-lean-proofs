module

public import PaperMath.Common.BSCNumerics
public import PaperMath.Common.RankSumLogBounds

@[expose] public section
namespace PaperMath
namespace C2
noncomputable section

def attemptCount (R : ℕ) : ℕ := Nat.ceil (3 * Real.log (R : ℝ) / Real.log 5)
def verificationHeight (J : ℕ) (sigma : ℝ) : ℕ := Nat.ceil (Real.logb 2 (4 * (J : ℝ) / sigma)) + 1
def majoritySamples (a : ℝ) : ℕ := 256 * Nat.ceil (Real.logb 2 a) + 1

theorem majoritySamples_pos (a : ℝ) : 0 < majoritySamples a := by unfold majoritySamples; omega
theorem majoritySamples_odd (a : ℝ) : Odd (majoritySamples a) := by
  refine ⟨128 * Nat.ceil (Real.logb 2 a), ?_⟩
  unfold majoritySamples
  omega

theorem log_R_gt_two {R : ℕ} (hR : 16 ≤ R) : 2 < Real.log (R : ℝ) := by
  have hRreal : (16 : ℝ) ≤ R := by exact_mod_cast hR
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hRreal
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [h16] at h
  linarith [two_thirds_lt_log_two]

/-- The source attempt count is positive and at most 3 ln R. -/
theorem attemptCount_bounds {R : ℕ} (hR : 16 ≤ R) :
    1 ≤ attemptCount R ∧ (attemptCount R : ℝ) ≤ 3 * Real.log (R : ℝ) := by
  have hlogR := log_R_gt_two hR
  have hlog5 : (3 : ℝ) / 2 < Real.log 5 := by linarith [Real.log_five_gt_d9]
  have hx : 0 < 3 * Real.log (R : ℝ) / Real.log 5 := by positivity
  have hceil := Nat.ceil_lt_add_one hx.le
  have hratio : 3 * Real.log (R : ℝ) / Real.log 5 ≤ 2 * Real.log (R : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 5)).mpr
    nlinarith
  constructor
  · exact Nat.ceil_pos.mpr hx
  · change (Nat.ceil (3 * Real.log (R : ℝ) / Real.log 5) : ℝ) ≤ _
    linarith

/-- The finite retry budget leaves fallback probability at most R^-3. -/
theorem attemptCount_geometric_bound {R : ℕ} (hR : 16 ≤ R) :
    (1 / 5 : ℝ) ^ attemptCount R ≤ 1 / (R : ℝ) ^ 3 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hc := Nat.le_ceil (3 * Real.log (R : ℝ) / Real.log 5)
  have hmul : 3 * Real.log (R : ℝ) ≤ (attemptCount R : ℝ) * Real.log 5 :=
    (div_le_iff₀ hlog5).mp hc
  calc
    _ = Real.exp ((attemptCount R : ℝ) * (-Real.log 5)) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      simp only [one_div]
    _ ≤ Real.exp (-(3 * Real.log (R : ℝ))) := Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp (-Real.log ((R : ℝ) ^ 3)) := by rw [Real.log_pow]; norm_num
    _ = _ := by rw [Real.exp_neg, Real.exp_log (pow_pos hRpos 3)]; simp only [one_div]

/-- The exact source majority sample count makes the coordinate error at most 1/a. -/
theorem majoritySamples_error {a : ℝ} (ha : 1 ≤ a) :
    Real.exp (-(majoritySamples a : ℝ) / 32) ≤ 1 / a := by
  have ha0 : 0 < a := by linarith
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha
  have hb0 : 0 ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) ha
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  have heq : Real.logb 2 a * Real.log 2 = Real.log a := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
  have hceil := Nat.le_ceil (Real.logb 2 a)
  have hcount : Real.log a ≤ (majoritySamples a : ℝ) / 32 := by
    simp only [majoritySamples, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left hlog2le hb0]
  calc
    _ ≤ Real.exp (-Real.log a) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log ha0]; simp only [one_div]

/-- The stronger proposal bound leaves ample room for the source success probability 0.9. -/
theorem majoritySamples_proposal_error {a : ℝ} (ha : 2 ≤ a) :
    Real.exp (-(majoritySamples a : ℝ) / 32) ≤ 1 / (16 * a) := by
  have ha0 : 0 < a := by linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hb : 1 ≤ Real.logb 2 a := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) ha
    simpa using h
  have heq : Real.logb 2 a * Real.log 2 = Real.log a := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
  have hceil := Nat.le_ceil (Real.logb 2 a)
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hcount : Real.log (16 * a) ≤ (majoritySamples a : ℝ) / 32 := by
    rw [Real.log_mul (by norm_num) ha0.ne', h16]
    simp only [majoritySamples, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left hlog2le (by linarith : 0 ≤ Real.logb 2 a)]
  calc
    _ ≤ Real.exp (-Real.log (16 * a)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; simp only [one_div]

/-- An explicit universal bound for the finite proposal and fallback sample counts. -/
theorem majoritySamples_le_log {a : ℝ} (ha : 2 ≤ a) :
    (majoritySamples a : ℝ) ≤ 1024 * Real.log a := by
  have hlog2 := two_thirds_lt_log_two
  have hlog2pos : 0 < Real.log (2 : ℝ) := by linarith
  have hlog : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha
  have hb0 : 0 ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) (by linarith)
  have hceil := Nat.ceil_lt_add_one hb0
  have hb : Real.logb 2 a ≤ (3 / 2 : ℝ) * Real.log a := by
    rw [Real.logb]
    apply (div_le_iff₀ hlog2pos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog2.le (by linarith : 0 ≤ Real.log a)]
  simp only [majoritySamples, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  nlinarith

end
end C2
end PaperMath
