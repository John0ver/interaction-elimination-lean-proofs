module

public import PaperMath.Common.BSCNumerics
public import PaperMath.Common.RankSumLogBounds

/-! Explicit scalar constants for the finite expected-call and pathwise caps in C.1. -/

@[expose] public section
namespace PaperMath
namespace CandidateTrials
noncomputable section

theorem trialCount_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Nat.ceil (4 * x) ∧ (Nat.ceil (4 * x) : ℝ) ≤ 5 * x := by
  have hlo := Nat.le_ceil (4 * x)
  have hhi := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * x)
  constructor
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ Nat.ceil (4 * x))
  · linarith

theorem raw_trial_cost_le (T : ℕ) (hT : 1 ≤ T) :
    8 * (Real.log 16 + Real.log 7) * (T : ℝ) +
        8 * (Real.log (10 * (T : ℝ)) + Real.log 7) * (8 / 7 : ℝ) ≤ 512 * T := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
  have h7 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)
  have h10 := Real.log_le_sub_one_of_pos (by positivity : 0 < 10 * (T : ℝ))
  have hmul := mul_le_mul_of_nonneg_right (by linarith : 8 * (Real.log 16 + Real.log 7) ≤ 168)
    (Nat.cast_nonneg T (α := ℝ))
  nlinarith

/-- The displayed expected-call expression is even bounded by 2560 tH. -/
theorem candidate_expected_cost_scalar {x : ℝ} (hx : 1 ≤ x) :
    let T := Nat.ceil (4 * x)
    8 * (Real.log 16 + Real.log 7) * (T : ℝ) +
        8 * (Real.log (10 * (T : ℝ)) + Real.log 7) * (8 / 7 : ℝ) ≤ 2560 * x := by
  dsimp only
  have ht := trialCount_bounds hx
  have h := raw_trial_cost_le (Nat.ceil (4 * x)) ht.1
  linarith

/-- A universal explicit cap constant; only the mathematical call count is bounded. -/
theorem candidate_deterministic_cap_scalar {x : ℝ} (hx : 1 ≤ x) :
    let T := Nat.ceil (4 * x)
    (T : ℝ) * (BSC.bitTestCap T : ℝ) ≤ (2 ^ 28 : ℝ) * x * Real.log (2 + x) := by
  dsimp only
  let T := Nat.ceil (4 * x)
  have ht := trialCount_bounds hx
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast ht.1
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (2 / 3 : ℝ) < Real.log (2 + x) := by
    apply two_thirds_lt_log_two.trans_le
    exact Real.log_le_log (by norm_num) (by linarith)
  have hlog80 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 80)
  have hlog : Real.log (16 * (T : ℝ)) ≤ 79 + Real.log (2 + x) := by
    have harg : 16 * (T : ℝ) ≤ 80 * (2 + x) := by dsimp [T]; nlinarith [ht.2]
    have h := Real.log_le_log (by positivity : 0 < 16 * (T : ℝ)) harg
    rw [Real.log_mul (by norm_num : (80 : ℝ) ≠ 0) (by positivity : 2 + x ≠ 0)] at h
    linarith
  have hb : 0 ≤ Real.logb 2 (16 * (T : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hbupper : Real.logb 2 (16 * (T : ℝ)) ≤ (3 / 2 : ℝ) * (79 + Real.log (2 + x)) := by
    rw [Real.logb]
    apply (div_le_iff₀ hlog2).mpr
    have hprod := mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
      (by linarith : 0 ≤ (3 / 2 : ℝ) * (79 + Real.log (2 + x)))
    nlinarith
  have hceil := Nat.ceil_lt_add_one hb
  have hcap : (BSC.bitTestCap T : ℝ) ≤ (2 ^ 24 : ℝ) * Real.log (2 + x) := by
    simp only [BSC.bitTestCap, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    norm_num at *
    nlinarith
  have hcost := mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg T (α := ℝ))
  have hTupper : (T : ℝ) ≤ 5 * x := ht.2
  have hmul := mul_le_mul_of_nonneg_right hTupper
    (by positivity : 0 ≤ (2 ^ 24 : ℝ) * Real.log (2 + x))
  change (T : ℝ) * (BSC.bitTestCap T : ℝ) ≤ _
  norm_num at hcost hmul ⊢
  nlinarith [mul_nonneg hx0.le (le_of_lt (lt_trans (by norm_num) hL))]

/-- A single constant supplies both source C.1 asymptotic forms. -/
theorem candidate_call_constants {x : ℝ} (hx : 1 ≤ x) :
    let T := Nat.ceil (4 * x)
    (8 * (Real.log 16 + Real.log 7) * (T : ℝ) +
        8 * (Real.log (10 * (T : ℝ)) + Real.log 7) * (8 / 7 : ℝ) ≤
      (2 ^ 28 : ℝ) * (x + Real.log (2 + x))) ∧
    ((T : ℝ) * (BSC.bitTestCap T : ℝ) ≤ (2 ^ 28 : ℝ) * x * Real.log (2 + x)) := by
  refine ⟨?_, candidate_deterministic_cap_scalar hx⟩
  have h := candidate_expected_cost_scalar hx
  have hlog : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  dsimp only at h ⊢
  norm_num
  nlinarith

end
end CandidateTrials
end PaperMath
