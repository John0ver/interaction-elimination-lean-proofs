module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-! The scalar likelihood and stopping-threshold bounds in (C.3)--(C.5).
The probability and stopping-time conclusions are separate obligations. -/

@[expose] public section
namespace PaperMath
namespace BSC
noncomputable section

def logOdds (p : ℝ) : ℝ := Real.log ((1 - p) / p)
def step (p : ℝ) (observedMismatch : Bool) : ℝ :=
  if observedMismatch then logOdds p else -logOdds p
def matchingMean (p : ℝ) : ℝ := (1 - p) * step p false + p * step p true
def oppositeMean (p : ℝ) : ℝ := p * step p false + (1 - p) * step p true

theorem half_lt_log_five_thirds : (1 : ℝ) / 2 < Real.log (5 / 3 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1 : ℝ) / 4) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem log_seven_lt_two : Real.log (7 : ℝ) < 2 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 7)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem logOdds_bounds {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8) :
    Real.log (5 / 3 : ℝ) ≤ logOdds p ∧ logOdds p ≤ Real.log 7 := by
  have hp0 : 0 < p := by linarith
  have hratio : (5 / 3 : ℝ) ≤ (1 - p) / p := (le_div_iff₀ hp0).mpr (by linarith)
  have hratio' : (1 - p) / p ≤ (7 : ℝ) := (div_le_iff₀ hp0).mpr (by linarith)
  exact ⟨Real.log_le_log (by norm_num) hratio,
    Real.log_le_log (div_pos (by linarith) hp0) hratio'⟩

theorem step_bounds {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8) (b : Bool) :
    -Real.log 7 ≤ step p b ∧ step p b ≤ Real.log 7 := by
  have h := logOdds_bounds hp hp'
  have hpos := half_lt_log_five_thirds
  cases b <;> simp only [step, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith

/-- Both signed drift inequalities in (C.4), including the strict 1/8 bound. -/
theorem drift_bounds {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8) :
    matchingMean p ≤ -(1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) ∧
    -(1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) < -(1 / 8 : ℝ) ∧
    (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) ≤ oppositeMean p ∧
    (1 / 8 : ℝ) < (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) := by
  have h := logOdds_bounds hp hp'
  have hpos := half_lt_log_five_thirds
  have hprod : (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) ≤ (1 - 2 * p) * logOdds p := by
    apply mul_le_mul (by linarith : (1 / 4 : ℝ) ≤ 1 - 2 * p) h.1
      (by linarith) (by linarith)
  simp only [matchingMean, oppositeMean, step, Bool.false_eq_true, ite_false, ite_true]
  constructor
  · nlinarith
  constructor
  · linarith
  constructor
  · nlinarith
  · linarith

def matchingWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
def oppositeWeight (p : ℝ) (b : Bool) : ℝ := if b then 1 - p else p

theorem response_weights {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∀ b, 0 ≤ matchingWeight p b) ∧ (∑ b : Bool, matchingWeight p b) = 1 ∧
    (∀ b, 0 ≤ oppositeWeight p b) ∧ (∑ b : Bool, oppositeWeight p b) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b; cases b <;> simp [matchingWeight] <;> linarith
  · simp [matchingWeight]
  · intro b; cases b <;> simp [oppositeWeight] <;> linarith
  · simp [oppositeWeight]

/-- Actual one-response likelihood ratio identity, used for the finite martingale. -/
theorem likelihood_mean_one {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (∑ b : Bool, matchingWeight p b * Real.exp (step p b)) = 1 ∧
    (∑ b : Bool, oppositeWeight p b * Real.exp (-step p b)) = 1 := by
  have h1 : 0 < 1 - p := by linarith
  have hc : Real.exp (logOdds p) = (1 - p) / p := Real.exp_log (div_pos h1 hp)
  have hneg : Real.exp (-logOdds p) = p / (1 - p) := by
    rw [Real.exp_neg, hc, inv_div]
  constructor <;> simp only [Fintype.sum_bool, matchingWeight, oppositeWeight, step,
    Bool.false_eq_true, ite_false, ite_true, neg_neg, hc, hneg]
  all_goals field_simp; ring

def bitTestCap (T : ℕ) : ℕ := 2 ^ 16 * Nat.ceil (Real.logb 2 (16 * (T : ℝ))) + 1

/-- The actual cap in (C.3) exceeds sixteen times the upper threshold. -/
theorem bitTestCap_ge_threshold (T : ℕ) (hT : 1 ≤ T) :
    16 * Real.log (10 * (T : ℝ)) ≤ (bitTestCap T : ℝ) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlog : Real.log (10 * (T : ℝ)) ≤ Real.log (16 * (T : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hb : 0 ≤ Real.logb 2 (16 * (T : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hceil := Nat.le_ceil (Real.logb 2 (16 * (T : ℝ)))
  have hmul := mul_le_mul_of_nonneg_right hlog2le hb
  have heq : Real.log 2 * Real.logb 2 (16 * (T : ℝ)) = Real.log (16 * (T : ℝ)) := by
    rw [Real.logb]
    field_simp
  rw [heq] at hmul
  simp only [bitTestCap, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  nlinarith [Nat.cast_nonneg (Nat.ceil (Real.logb 2 (16 * (T : ℝ)))) (α := ℝ)]

/-- The final scalar estimate in (C.5), with the source cap and constants. -/
theorem bitTestCap_exponential_bound (T : ℕ) (hT : 1 ≤ T) :
    Real.exp (-(bitTestCap T : ℝ) / (512 * Real.log 7 ^ 2)) ≤ (1 : ℝ) / 16 := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hb : 1 ≤ Real.logb 2 (16 * (T : ℝ)) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by norm_num; linarith)
  have hceil := Nat.le_ceil (Real.logb 2 (16 * (T : ℝ)))
  have hn : (65536 : ℝ) ≤ (bitTestCap T : ℝ) := by
    simp only [bitTestCap, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    nlinarith
  have h7 : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
  have h7sq : Real.log (7 : ℝ) ^ 2 < 4 := by nlinarith [log_seven_lt_two]
  have hd : 0 < 512 * Real.log 7 ^ 2 := by positivity
  have h16 : Real.log (16 : ℝ) ≤ 15 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    norm_num at h
    exact h
  have hnratio : (16 : ℝ) ≤ (bitTestCap T : ℝ) / (512 * Real.log 7 ^ 2) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  calc
    _ ≤ Real.exp (-Real.log 16) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 16)]; norm_num

end
end BSC
end PaperMath
