module

public import PaperMath.Appendix.C2
public import PaperMath.Common.CandidateThresholds

/-! C.2. The least-power characterizations of J, proposal length, verification height and fallback length. -/
@[expose] public section
namespace PaperMath.C2
noncomputable section
open scoped Classical


/-- The logarithmic retry threshold is exactly the smallest integer
whose power of five covers the cubed dimension. -/
theorem attempt_least {R : ℕ} (hR : 0 < R) :
    IsLeast {k : ℕ | R^3 ≤ 5^k} (attemptCount R) := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hh (k : ℕ) : attemptCount R ≤ k ↔ R^3 ≤ 5^k := by
    have e : Real.log ((R:ℝ)^3) ≤ Real.log ((5:ℝ)^k) ↔ R^3 ≤ 5^k := by
      rw [Real.log_le_log_iff (by positivity) (by positivity)]
      norm_cast
    rw [attemptCount,Nat.ceil_le,div_le_iff₀ h5,← e,Real.log_pow,Real.log_pow,Nat.cast_ofNat]
  exact ⟨(hh _).mp le_rfl,fun k hk => (hh k).mpr hk⟩

theorem power_least {x : ℝ} (hx : 0 < x) :
    IsLeast {k : ℕ | x ≤ 2^k} ⌈Real.logb 2 x⌉₊ := by
  have hh (k : ℕ) : ⌈Real.logb 2 x⌉₊ ≤ k ↔ x ≤ 2^k := by
    rw [Nat.ceil_le,Real.logb_le_iff_le_rpow (by norm_num) hx,Real.rpow_natCast]
  exact ⟨(hh _).mp le_rfl,fun k hk => (hh k).mpr hk⟩

/-- C.13 and C.15 with one common convention at exact powers of two. -/
theorem thresholds {R r : ℕ} (hR : 16 ≤ R) (hr : 1 ≤ r) {σ : ℝ} (hs : 0 < σ) :
    let J := attemptCount R
    let H := verificationHeight J σ
    ∃ a b c : ℕ,
      IsLeast {k : ℕ | 4 * (J:ℝ) ≤ (2:ℝ)^k * σ} a ∧ H = a+1 ∧
      IsLeast {k : ℕ | r+1 ≤ (2:ℕ)^k} b ∧ majoritySamples ((r:ℝ)+1) = 256*b+1 ∧
      IsLeast {k : ℕ | 4 * (r:ℝ) ≤ (2:ℝ)^k * σ} c ∧
        majoritySamples (4 * (r:ℝ) / σ) = 256*c+1 := by
  intro J H
  have hJ : 1 ≤ J := (attemptCount_bounds hR).1
  have hh (n : ℕ) (hn : 1 ≤ n) : IsLeast {k : ℕ | 4 * (n:ℝ) ≤ (2:ℝ)^k * σ}
      ⌈Real.logb 2 (4*(n:ℝ)/σ)⌉₊ := by
    simpa only [div_le_iff₀ hs] using power_least (show 0 < 4*(n:ℝ)/σ by positivity)
  refine ⟨_,Nat.clog 2 (r+1),_,hh J hJ,rfl,
    CandidateVerifier.Exact.least_exponent _,?_,hh r hr,rfl⟩
  rw [majoritySamples,← CandidateVerifier.Exact.ceiling (r+1) (by omega),Nat.cast_add,Nat.cast_one]

end
end PaperMath.C2
