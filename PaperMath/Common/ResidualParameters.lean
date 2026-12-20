module

public import PaperMath.Common.GeometricUpperOptimization

/-! Exact integer parameters and the strict numerical margin in (K.4), (K.8).
No running-time or bit-complexity claim is involved. -/
@[expose] public section
namespace PaperMath
namespace ResidualParameters
noncomputable section

def ell (r : ℕ) : ℕ := Nat.clog 2 (r + 1)
def cutoff (r : ℕ) : ℕ := Nat.floor (Real.sqrt ((r : ℝ) / ell r))

theorem ell_eq_ceil (r : ℕ) :
    ell r = Nat.ceil (Real.logb 2 ((r : ℝ) + 1)) := by
  simpa only [ell, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    (Real.natCeil_logb_natCast 2 (r + 1)).symm

theorem ell_bounds {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ ell r ∧ ell r ≤ r ∧
      (ell r : ℝ) ≤ 2 * Real.logb 2 ((r : ℝ) + 1) := by
  have hpos : 0 < ell r := by
    have h := ceil_logb_two_pos hr
    rw [← ell_eq_ceil] at h
    exact_mod_cast h
  have hpow : r + 1 ≤ 2 ^ r := by
    exact r.lt_two_pow_self
  exact ⟨hpos, Nat.clog_le_of_le_pow hpow, by
    rw [ell_eq_ceil]
    exact ceil_logb_two_le_double hr⟩

theorem cutoff_bounds {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ cutoff r ∧ (cutoff r : ℝ) ≤ Real.sqrt ((r : ℝ) / ell r) ∧
      Real.sqrt ((r : ℝ) / ell r) < (cutoff r : ℝ) + 1 := by
  have he := ell_bounds hr
  have hepos : (0 : ℝ) < ell r := by exact_mod_cast he.1
  have her : (ell r : ℝ) ≤ r := by exact_mod_cast he.2.1
  have hdiv : (1 : ℝ) ≤ (r : ℝ) / ell r :=
    (le_div_iff₀ hepos).mpr (by simpa using her)
  refine ⟨?_, Nat.floor_le (Real.sqrt_nonneg _), Nat.lt_floor_add_one _⟩
  exact (Nat.one_le_floor_iff _).mpr ((Real.one_le_sqrt).mpr hdiv)

/-- The cutoff is precisely the largest integer with D² ell ≤ r. -/
theorem cutoff_integer_choice {r : ℕ} (hr : 1 ≤ r) :
    cutoff r ^ 2 * ell r ≤ r ∧
      ∀ d : ℕ, d ^ 2 * ell r ≤ r → d ≤ cutoff r := by
  have hep : (0 : ℝ) < ell r := by exact_mod_cast (ell_bounds hr).1
  have hsq := Real.sq_sqrt (show 0 ≤ (r : ℝ) / ell r by positivity)
  have hb := cutoff_bounds hr
  constructor
  · have hD0 : (0 : ℝ) ≤ cutoff r := Nat.cast_nonneg _
    have hDr : (cutoff r : ℝ) ^ 2 ≤ (r : ℝ) / ell r := by
      nlinarith [Real.sqrt_nonneg ((r : ℝ) / ell r), hb.2.1]
    have h := (le_div_iff₀ hep).mp hDr
    exact_mod_cast h
  · intro d hd
    have hdreal : (d : ℝ) ^ 2 * ell r ≤ (r : ℝ) := by exact_mod_cast hd
    have hddiv : (d : ℝ) ^ 2 ≤ (r : ℝ) / ell r := (le_div_iff₀ hep).mpr hdreal
    apply (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr
    nlinarith [Real.sqrt_nonneg ((r : ℝ) / ell r), Nat.cast_nonneg d (α := ℝ)]

theorem cutoff_le_dimension {r : ℕ} (hr : 1 ≤ r) : cutoff r ≤ r := by
  have h := (cutoff_integer_choice hr).1
  have he := (ell_bounds hr).1
  have hd := (cutoff_bounds hr).1
  nlinarith [Nat.mul_le_mul_left (cutoff r ^ 2) he]

/-- The strict middle inequality in (K.8), for the exact natural cutoff. -/
theorem cost_lt_two_sqrt {r : ℕ} (hr : 1 ≤ r) :
    (cutoff r : ℝ) * ell r + (r : ℝ) / ((cutoff r : ℝ) + 1) <
      2 * Real.sqrt ((r : ℝ) * ell r) := by
  have he := ell_bounds hr
  have hd := cutoff_bounds hr
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hep : (0 : ℝ) < ell r := by exact_mod_cast he.1
  let u := Real.sqrt ((r : ℝ) / ell r)
  let v := Real.sqrt ((r : ℝ) * ell r)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos hrp hep)
  have hv : 0 < v := Real.sqrt_pos.mpr (mul_pos hrp hep)
  have hu2 : u ^ 2 = (r : ℝ) / ell r := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = (r : ℝ) * ell r := Real.sq_sqrt (by positivity)
  have hur : u ^ 2 * ell r = (r : ℝ) := by
    rw [hu2, div_mul_cancel₀ _ hep.ne']
  have huv : u * (ell r : ℝ) = v := by
    have hs : (u * (ell r : ℝ)) ^ 2 = v ^ 2 := by nlinarith [hur]
    nlinarith [mul_pos hu hep]
  have hprod : u * v = (r : ℝ) := by rw [← huv]; nlinarith [hur]
  have hfirst : (cutoff r : ℝ) * ell r ≤ v := by
    rw [← huv]
    exact mul_le_mul_of_nonneg_right hd.2.1 hep.le
  have hsecond : (r : ℝ) / ((cutoff r : ℝ) + 1) < v := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_lt_mul_of_pos_right hd.2.2 hv]
  change _ < 2 * v
  linarith

theorem cost_lt_three_scale {r : ℕ} (hr : 1 ≤ r) :
    (cutoff r : ℝ) * ell r + (r : ℝ) / ((cutoff r : ℝ) + 1) <
      3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) := by
  apply (cost_lt_two_sqrt hr).trans_le
  rw [ell_eq_ceil]
  exact two_sqrt_ceil_logb_le_three hr

/-- The remaining two comparisons displayed in (K.8). -/
theorem sqrt_scale_comparison {r : ℕ} (hr : 1 ≤ r) :
    2 * Real.sqrt ((r : ℝ) * ell r) ≤
      2 * Real.sqrt 2 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) ∧
    2 * Real.sqrt 2 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) <
      3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) := by
  have he := (ell_bounds hr).2.2
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hl := one_le_logb_two_succ hr
  have hs : Real.sqrt ((r : ℝ) * ell r) ≤
      Real.sqrt (2 * ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1))) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hs
  have h2 : 2 * Real.sqrt (2 : ℝ) < 3 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hU : 0 < Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) :=
    Real.sqrt_pos.mpr (mul_pos hrp (by linarith))
  exact ⟨by nlinarith, mul_lt_mul_of_pos_right h2 hU⟩

end
end ResidualParameters
end PaperMath
