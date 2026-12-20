module

public import PaperMath.Common.C2Numerics

/-! The complete scalar threshold chains in (C.14), final PDF physical p.38. -/

@[expose] public section
namespace PaperMath
namespace C2
noncomputable section

theorem confidence_parameters {R m : ℕ} {delta : ℝ} (hR : 16 ≤ R) (hm : 1 ≤ m)
    (hd : 0 < delta) (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) :
    0 < delta / (m : ℝ) ∧ delta / (m : ℝ) ≤ 1 ∧ 2 < Real.log (1 / delta) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogR := log_R_gt_two hR
  have hmono : Real.log (R : ℝ) ≤ Real.log ((R : ℝ) + 1) := Real.log_le_log hRpos (by linarith)
  have hLgt : 2 < Real.log (1 / delta) := by linarith
  have hdlog : Real.log delta < 0 := by
    rw [one_div, Real.log_inv] at hLgt
    linarith
  have hdlt : delta < 1 := by
    simpa only [Real.exp_zero] using (Real.log_lt_iff_lt_exp hd).mp hdlog
  refine ⟨div_pos hd hmpos, (div_le_iff₀ hmpos).mpr (by linarith), hLgt⟩

theorem verificationHeight_pos (J : ℕ) (sigma : ℝ) : 1 ≤ verificationHeight J sigma := by
  unfold verificationHeight
  omega

/-- The integer height from (C.13) makes wrong acceptance at most sigma/(4J). -/
theorem verificationHeight_error (J : ℕ) (hJ : 1 ≤ J) {sigma : ℝ}
    (hs : 0 < sigma) (hs1 : sigma ≤ 1) :
    Real.exp (-(verificationHeight J sigma : ℝ)) ≤ sigma / (4 * (J : ℝ)) := by
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have harg : 1 ≤ 4 * (J : ℝ) / sigma := (le_div_iff₀ hs).mpr (by linarith)
  have hargpos : 0 < 4 * (J : ℝ) / sigma := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog0 : 0 ≤ Real.log (4 * (J : ℝ) / sigma) := Real.log_nonneg harg
  have hlogle : Real.log (4 * (J : ℝ) / sigma) ≤ Real.logb 2 (4 * (J : ℝ) / sigma) := by
    rw [Real.logb]
    apply (le_div_iff₀ hlog2).mpr
    nlinarith
  have hceil := Nat.le_ceil (Real.logb 2 (4 * (J : ℝ) / sigma))
  have hH : Real.log (4 * (J : ℝ) / sigma) ≤ (verificationHeight J sigma : ℝ) := by
    simp only [verificationHeight, Nat.cast_add, Nat.cast_one]
    linarith
  calc
    _ ≤ Real.exp (-Real.log (4 * (J : ℝ) / sigma)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log hargpos, inv_div]

theorem threshold_log_product_bound {R : ℕ} {L : ℝ} (hR : 16 ≤ R)
    (hL : Real.log ((R : ℝ) + 1) ≤ L) :
    Real.log (12 * (R : ℝ) * Real.log (R : ℝ)) ≤ 3 * L := by
  have hRreal : (16 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hlogR := log_R_gt_two hR
  have hlogRle : Real.log (R : ℝ) ≤ L :=
    (Real.log_le_log hRpos (by linarith : (R : ℝ) ≤ (R : ℝ) + 1)).trans hL
  have h12 : Real.log (12 : ℝ) ≤ L :=
    (Real.log_le_log (by norm_num) (by linarith : (12 : ℝ) ≤ R)).trans hlogRle
  have hloglog := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (R : ℝ))
  rw [Real.log_mul (by positivity) (by linarith : Real.log (R : ℝ) ≠ 0),
    Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) hRpos.ne']
  linarith

/-- The first full numerical chain in (C.14), with the source J and H. -/
theorem verificationHeight_le_seven_L {R m : ℕ} {delta : ℝ}
    (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R) (hd : 0 < delta)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) :
    (verificationHeight (attemptCount R) (delta / (m : ℝ)) : ℝ) ≤
      (Real.log (1 / delta) + Real.log (12 * (R : ℝ) * Real.log (R : ℝ))) / Real.log 2 + 2 ∧
    (Real.log (1 / delta) + Real.log (12 * (R : ℝ) * Real.log (R : ℝ))) / Real.log 2 + 2 ≤
      7 * Real.log (1 / delta) := by
  obtain ⟨hspos, hs1, hLgt⟩ := confidence_parameters hR hm hd hL
  obtain ⟨hJ, hJupper⟩ := attemptCount_bounds hR
  have hJ1 : (1 : ℝ) ≤ attemptCount R := by exact_mod_cast hJ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmRreal : (m : ℝ) ≤ R := by exact_mod_cast hmR
  have hlogR := log_R_gt_two hR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg1 : 1 ≤ 4 * (attemptCount R : ℝ) / (delta / (m : ℝ)) :=
    (le_div_iff₀ hspos).mpr (by linarith)
  have hb0 : 0 ≤ Real.logb 2 (4 * (attemptCount R : ℝ) / (delta / (m : ℝ))) :=
    Real.logb_nonneg (by norm_num) harg1
  have hceil := Nat.ceil_lt_add_one hb0
  have harg : 4 * (attemptCount R : ℝ) / (delta / (m : ℝ)) ≤
      (12 * (R : ℝ) * Real.log (R : ℝ)) / delta := by
    rw [div_div_eq_mul_div]
    apply (div_le_div_iff_of_pos_right hd).mpr
    have hprod := mul_le_mul hJupper hmRreal hm0 (by linarith : 0 ≤ 3 * Real.log (R : ℝ))
    nlinarith
  have hlogs := Real.log_le_log (lt_of_lt_of_le zero_lt_one harg1) harg
  rw [Real.log_div (by positivity) hd.ne'] at hlogs
  have hLid : Real.log (1 / delta) = -Real.log delta := by rw [one_div, Real.log_inv]
  have hbase : Real.logb 2 (4 * (attemptCount R : ℝ) / (delta / (m : ℝ))) ≤
      (Real.log (1 / delta) + Real.log (12 * (R : ℝ) * Real.log (R : ℝ))) / Real.log 2 := by
    rw [Real.logb]
    apply div_le_div_of_nonneg_right _ hlog2.le
    rw [hLid]
    linarith
  constructor
  · simp only [verificationHeight, Nat.cast_add, Nat.cast_one]
    linarith
  · have hprod := threshold_log_product_bound hR hL
    have hfrac : (Real.log (1 / delta) + Real.log (12 * (R : ℝ) * Real.log (R : ℝ))) / Real.log 2 ≤
        6 * Real.log (1 / delta) := by
      apply (div_le_iff₀ hlog2).mpr
      have hmul := mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
        (by linarith : 0 ≤ 6 * Real.log (1 / delta))
      nlinarith
    linarith

/-- The second full numerical chain in (C.14), for the actual sigma = delta/m. -/
theorem fallback_log_le_four_L {R m r : ℕ} {delta : ℝ}
    (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R) (hr : 1 ≤ r) (hrR : r ≤ R)
    (hd : 0 < delta) (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) :
    Real.log (4 * (r : ℝ) / (delta / (m : ℝ))) ≤
      Real.log (1 / delta) + Real.log (4 * (R : ℝ) ^ 2) ∧
    Real.log (1 / delta) + Real.log (4 * (R : ℝ) ^ 2) ≤ 4 * Real.log (1 / delta) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hRreal : (16 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hmRreal : (m : ℝ) ≤ R := by exact_mod_cast hmR
  have hrRreal : (r : ℝ) ≤ R := by exact_mod_cast hrR
  have harg : 4 * (r : ℝ) / (delta / (m : ℝ)) ≤ (4 * (R : ℝ) ^ 2) / delta := by
    rw [div_div_eq_mul_div]
    apply (div_le_div_iff_of_pos_right hd).mpr
    nlinarith [mul_le_mul hrRreal hmRreal hmpos.le hRpos.le]
  have hlogs := Real.log_le_log (by positivity : 0 < 4 * (r : ℝ) / (delta / (m : ℝ))) harg
  rw [Real.log_div (by positivity) hd.ne'] at hlogs
  have hLid : Real.log (1 / delta) = -Real.log delta := by rw [one_div, Real.log_inv]
  constructor
  · rw [hLid]
    linarith
  · have hlogRle : Real.log (R : ℝ) ≤ Real.log (1 / delta) :=
      (Real.log_le_log hRpos (by linarith : (R : ℝ) ≤ (R : ℝ) + 1)).trans hL
    have h4 : Real.log (4 : ℝ) ≤ Real.log (1 / delta) :=
      (Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ R)).trans hlogRle
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero _ hRpos.ne'), Real.log_pow]
    norm_num
    linarith

end
end C2
end PaperMath
