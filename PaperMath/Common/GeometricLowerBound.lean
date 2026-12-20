module

public import PaperMath.Common.CertificateCounting
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

/-- The coordinate sample size used after (A.9) leaves at most half the roots isolated. -/
theorem exists_half_isolation_size {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (hr : 1 ≤ Fintype.card ι)
    (hb : cellDeficit C ≤ (Fintype.card ι : ℝ) - 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card ι ∧ (k : ℝ) ≤ cellDeficit C + 2 ∧
      2 * (2 : ℝ) ^ (Fintype.card ι - k) ≤ C.toFinset.card := by
  let k := Nat.ceil (cellDeficit C) + 1
  have hb0 := cellDeficit_nonneg hC
  have hceil : Nat.ceil (cellDeficit C) ≤ Fintype.card ι - 1 := by
    apply Nat.ceil_le.mpr
    simpa [Nat.cast_sub hr] using hb
  have hkr : k ≤ Fintype.card ι := by omega
  have hkupper : (k : ℝ) ≤ cellDeficit C + 2 := by
    dsimp [k]
    have hc := Nat.ceil_lt_add_one hb0
    push_cast
    linarith
  refine ⟨k, by omega, hkr, hkupper, ?_⟩
  have hn : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hn).mp
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
  norm_num only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [Nat.cast_sub hkr]
  have hc := Nat.le_ceil (cellDeficit C)
  have hkeq : (k : ℝ) = (Nat.ceil (cellDeficit C) : ℝ) + 1 := by simp [k]
  unfold cellDeficit at hc hkeq
  linarith

/-- Universal square-root lower bound, with the explicit valid constant 1/3. -/
theorem sqrt_le_three_cellObjective {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (hr : 1 ≤ Fintype.card ι) :
    Real.sqrt (Fintype.card ι : ℝ) ≤ 3 * cellObjective C := by
  have hb := cellDeficit_nonneg hC
  have hT := meanCertificate_nonneg C
  have hS := one_le_cellObjective hC hr
  have hr0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hsq : (Fintype.card ι : ℝ) ≤ 6 * (cellObjective C) ^ 2 := by
    by_cases hsmall : cellDeficit C ≤ (Fintype.card ι : ℝ) - 1
    · obtain ⟨k, hk, hkr, hkb, hhalf⟩ := exists_half_isolation_size hC hr hsmall
      have hcount := meanCertificate_counting_bound hC k hk hkr
      have hn : (0 : ℝ) < C.toFinset.card := by
        exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
      have hhalf' := mul_le_mul_of_nonneg_left hhalf hr0
      have hrT : (Fintype.card ι : ℝ) ≤ 2 * (k : ℝ) * meanCertificate C := by
        apply (mul_le_mul_iff_right₀ hn).mp
        nlinarith
      have hkT := mul_le_mul_of_nonneg_right hkb hT
      unfold cellObjective at hS ⊢
      nlinarith [sq_nonneg (cellDeficit C), sq_nonneg (meanCertificate C)]
    · unfold cellObjective at hS ⊢
      nlinarith
  have htarget : (Fintype.card ι : ℝ) ≤ (3 * cellObjective C) ^ 2 := by
    nlinarith [sq_nonneg (cellObjective C)]
  exact (Real.sqrt_le_left (by linarith : 0 ≤ 3 * cellObjective C)).mpr htarget

theorem sqrt_third_le_geometricF (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : 1 ≤ Fintype.card ι) :
    (1 / 3 : ℝ) * Real.sqrt (Fintype.card ι : ℝ) ≤ geometricF W := by
  have h := sqrt_le_three_cellObjective (optimalCell_spec W).1.1 hr
  change (1 / 3 : ℝ) * Real.sqrt (Fintype.card ι : ℝ) ≤ cellObjective (optimalCell W)
  linarith

/-- The complete comparison and lower-bound part (A.7). The separate coding
upper bound (A.8) is not claimed by this theorem. -/
theorem appendix_A3_lower_and_comparison (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : 1 ≤ Fintype.card ι) :
    max 1 ((1 / 3 : ℝ) * Real.sqrt (Fintype.card ι : ℝ)) ≤ geometricF W ∧
      geometricF W ≤ geometricG W ∧ geometricG W ≤ (Fintype.card ι : ℝ) := by
  exact ⟨max_le (one_le_geometricF W hr) (sqrt_third_le_geometricF W hr),
    geometricF_le_geometricG W, geometricG_le_card W⟩

end
end PaperMath
