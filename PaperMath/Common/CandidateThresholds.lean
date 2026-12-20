module

public import PaperMath.Common.CandidateDraw

/-! C.1. Exact floor and ceiling identities for the dyadic law, trial count and test cap. -/
@[expose] public section
namespace PaperMath.CandidateVerifier.Exact
noncomputable section
open scoped Classical
open BSC FiniteStopping CandidateTrials FiniteProductLaw 


/-- The two ceiling descriptions in (C.3) and the last paragraph of C.1. -/
theorem ceiling (n : ℕ) (hn : 0 < n) :
    ⌈Real.logb 2 (n:ℝ)⌉₊ = Nat.clog 2 n := by
  have hh (k : ℕ) : ⌈Real.logb 2 (n:ℝ)⌉₊ ≤ k ↔ Nat.clog 2 n ≤ k := by
    rw [Nat.ceil_le,Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      Real.rpow_natCast,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    norm_cast
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

theorem test_cap (T : ℕ) (hT : 1 ≤ T) :
    bitTestCap T = 2 ^ 16 * Nat.clog 2 (16*T) + 1 := by
  have hc := ceiling (16*T) (by positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hc
  exact congrArg (fun b => 2^16 * b + 1) hc

theorem least_exponent (n : ℕ) :
    IsLeast {k : ℕ | n ≤ 2^k} (Nat.clog 2 n) :=
  ⟨Nat.le_pow_clog (by decide) _, fun _ h => (Nat.clog_le_iff_le_pow (by decide)).mpr h⟩

theorem ceiling_cast (r : ℚ) : ⌈(r:ℝ)⌉₊ = ⌈r⌉₊ := by
  have hh (k : ℕ) : ⌈(r:ℝ)⌉₊ ≤ k ↔ ⌈r⌉₊ ≤ k := by
    rw [Nat.ceil_le,Nat.ceil_le]
    exact_mod_cast (Iff.rfl : r ≤ (k:ℚ) ↔ r ≤ (k:ℚ))
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

theorem trial_count {ι : Type*} [Fintype ι] (a : ι → ℚ) (H : ℕ) :
    verificationTrials (certificateMass (fun i => (a i:ℝ))) H =
      ⌈(4:ℚ) * (∑ i, a i) * H⌉₊ := by
  rw [← ceiling_cast]
  simp [verificationTrials,certificateMass]

theorem floor_cast (r : ℚ) : ⌊(r:ℝ)⌋₊ = ⌊r⌋₊ := by
  by_cases h : 0 ≤ r
  · have hr : 0 ≤ (r:ℝ) := by exact_mod_cast h
    have hh (k : ℕ) : k ≤ ⌊(r:ℝ)⌋₊ ↔ k ≤ ⌊r⌋₊ := by
      rw [Nat.le_floor_iff hr,Nat.le_floor_iff h]
      exact_mod_cast (Iff.rfl : (k:ℚ) ≤ r ↔ (k:ℚ) ≤ r)
    exact le_antisymm ((hh _).mp le_rfl) ((hh _).mpr le_rfl)
  · have hl : r < 0 := not_le.mp h
    have hr : (r:ℝ) < 0 := by exact_mod_cast hl
    rw [Nat.floor_of_nonpos hr.le,Nat.floor_of_nonpos hl.le]

theorem rounded_entry (a t : ℚ) (Q : ℕ) :
    ⌊(Q:ℝ) * ((a:ℝ)/t)⌋₊ = ⌊(Q:ℚ) * (a/t)⌋₊ := by
  rw [← floor_cast]
  simp

end
end PaperMath.CandidateVerifier.Exact
