module

public import PaperMath.Common.GeometricUpperOptimization

@[expose] public section

namespace PaperMath

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h

/-- A uniform elementary growth bound, used only for the constants in G.1. -/
theorem logb_two_add_one_le_four_sqrt {r : ℝ} (hr : 0 ≤ r) :
    Real.logb 2 (r + 1) ≤ 4 * Real.sqrt r := by
  have harg : 0 < r + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr harg)
  rw [Real.log_sqrt harg.le] at hlog
  have hroot : Real.sqrt (r + 1) ≤ Real.sqrt r + 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg r]
  rw [Real.logb]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  nlinarith [mul_le_mul_of_nonneg_left half_le_log_two (Real.sqrt_nonneg r)]

theorem logb_two_add_one_le_four_mul {r : ℝ} (hr : 1 ≤ r) :
    Real.logb 2 (r + 1) ≤ 4 * r := by
  have hr0 : 0 ≤ r := by linarith
  have hs : Real.sqrt r ≤ r := Real.sqrt_le_iff.mpr ⟨hr0, by nlinarith⟩
  linarith [logb_two_add_one_le_four_sqrt hr0]

/-- The large-mass and bounded-dimension branches of G.1 reduce to this bound. -/
theorem sqrt_log_le_of_linear_bound {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hlin : r ≤ 24 * B) : Real.sqrt (r * Real.logb 2 (r + 1)) ≤ 128 * B := by
  have hr0 : 0 ≤ r := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hlog := logb_two_add_one_le_four_mul hr
  have hsq := (sq_le_sq₀ hr0 (by positivity : 0 ≤ 24 * B)).mpr hlin
  nlinarith [mul_le_mul_of_nonneg_left hlog hr0, sq_nonneg B]

/-- A large value of M already supplies a quarter of the logarithmic scale. -/
theorem logb_two_add_one_le_four_log {r N : ℝ} (hr : 0 ≤ r) (hN : 1 ≤ N)
    (hpow : r ≤ N ^ 4) :
    Real.logb 2 (r + 1) ≤ 4 * Real.logb 2 (N + 1) := by
  have hN0 : 0 ≤ N := by linarith
  have harg : r + 1 ≤ (N + 1) ^ 4 := by
    nlinarith [pow_nonneg hN0 3, sq_nonneg N]
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < r + 1) harg
  simpa [Real.logb_pow] using h

/-- The small-M branch converts the packing product into a stronger power bound. -/
theorem packing_small_mass_power_bound {r c N : ℝ} (hr : 0 < r)
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hlin : r ≤ 24 * c * N)
    (hpow : N ^ 4 ≤ r) : r * Real.sqrt r ≤ 576 * c ^ 2 := by
  let q := Real.sqrt r
  have hq : 0 < q := Real.sqrt_pos.mpr hr
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr.le
  have hN2 : N ^ 2 ≤ q := by
    apply (sq_le_sq₀ (sq_nonneg N) hq.le).mp
    nlinarith [hpow, hq2]
  have hsq := (sq_le_sq₀ hr.le (by positivity : 0 ≤ 24 * c * N)).mpr hlin
  have hbound : r * r ≤ 576 * c ^ 2 * q := by
    nlinarith [mul_le_mul_of_nonneg_left hN2 (by positivity : 0 ≤ 576 * c ^ 2)]
  apply le_of_mul_le_mul_right (a := q) _ hq
  change (r * q) * q ≤ (576 * c ^ 2) * q
  calc
    (r * q) * q = r * r := by nlinarith [hq2]
    _ ≤ _ := hbound

/-- Uniform explicit constants for G.1, including b=0 and all small dimensions.
The packing hypothesis is the independently proved finite combinatorial bound
(G.5), not the square-root conclusion. -/
theorem packing_sqrt_lower {r b : ℕ} {M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (hzero : b = 0 → (r : ℝ) ≤ M)
    (hpack : 24 ≤ r → M < (r : ℝ) / 24 →
      (r : ℝ) / (24 * (M + 1)) * Real.logb 2 (M + 2) ≤ (b : ℝ) + 1) :
    (1 : ℝ) / 128 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) ≤
      (b : ℝ) + M := by
  let B := (b : ℝ) + M
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hB : 0 ≤ B := add_nonneg (Nat.cast_nonneg _) hM
  suffices h : Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) ≤ 128 * B by
    dsimp [B] at h
    linarith
  by_cases hlin : (r : ℝ) ≤ 24 * B
  · exact sqrt_log_le_of_linear_bound hr1 hB hlin
  have hb : 1 ≤ b := by
    by_contra h
    have hb0 : b = 0 := by omega
    have hz := hzero hb0
    have hB_eq : B = M := by simp [B, hb0]
    rw [hB_eq] at hlin
    exact hlin (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hr24 : 24 ≤ r := by
    by_contra h
    have hrs : (r : ℝ) < 24 := by exact_mod_cast (by omega : r < 24)
    exact hlin (by linarith)
  have hMsmall : M < (r : ℝ) / 24 := by
    dsimp [B] at hlin
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  let c := (b : ℝ) + 1
  let N := M + 1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hN : 1 ≤ N := by dsimp [N]; linarith
  have hN0 : 0 ≤ N := by linarith
  have hcB : c ≤ 2 * B := by dsimp [c, B]; linarith
  have hNB : N ≤ 2 * B := by dsimp [N, B]; linarith
  have hp := hpack hr24 hMsmall
  have hp' : ((r : ℝ) * Real.logb 2 (N + 1)) / (24 * N) ≤ c := by
    simpa [c, N, div_mul_eq_mul_div, show M + 1 + 1 = M + 2 by ring] using hp
  have hprod : (r : ℝ) * Real.logb 2 (N + 1) ≤ 24 * c * N := by
    have h := (div_le_iff₀ (by positivity : 0 < 24 * N)).mp hp'
    nlinarith
  have hlog1 : 1 ≤ Real.logb 2 (N + 1) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ N + 1)
    simpa using h
  have hsmalllin : (r : ℝ) ≤ 24 * c * N := by
    nlinarith [mul_le_mul_of_nonneg_left hlog1 hr0]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  by_cases hpow : (r : ℝ) ≤ N ^ 4
  · have hlogs := logb_two_add_one_le_four_log hr0 hN hpow
    have hmul := mul_le_mul_of_nonneg_left hlogs hr0
    have hcn := mul_le_mul hcB hNB hN0 (by positivity : 0 ≤ 2 * B)
    nlinarith [sq_nonneg B]
  · have hpow' : N ^ 4 ≤ (r : ℝ) := le_of_not_ge hpow
    have hpower := packing_small_mass_power_bound (by linarith : (0 : ℝ) < r)
      hc hN0 hsmalllin hpow'
    have hlogs := logb_two_add_one_le_four_sqrt hr0
    have hmul := mul_le_mul_of_nonneg_left hlogs hr0
    have hc2 := (sq_le_sq₀ hc (by positivity : 0 ≤ 2 * B)).mpr hcB
    nlinarith [sq_nonneg B]

end PaperMath
