module

public import PaperMath.Common.FiniteEntropy
public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-! The communication entropy bound used in E.4. The Kraft bound comes from
an actual prefix-free binary code; discarded paths may carry the remaining mass. -/
@[expose] public section
namespace PaperMath.PrefixCommunication
noncomputable section
open scoped Classical

theorem mass_log_ratio_le {p g k : ℝ} (hp : 0 ≤ p) (hg : 0 < g) (hk : 0 < k) :
    p * (Real.log g + Real.log k - Real.log p) ≤ g * k - p := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · simp only [zero_mul, sub_zero]
    exact mul_nonneg hg.le hk.le
  · have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos hg hk) hp)) hp.le
    rw [Real.log_div (mul_ne_zero hg.ne' hk.ne') hp.ne', Real.log_mul hg.ne' hk.ne'] at h
    have he : p * (g * k / p - 1) = g * k - p := by field_simp
    exact he ▸ h

theorem log_half_pow (n : ℕ) : Real.log ((1 / 2 : ℝ) ^ n) = -(n : ℝ) * Real.log 2 := by
  rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one]
  ring

/-- Subprobability masses, with a per-leaf upper bound, force this much
expected code length. The zero-completion case is included. -/
theorem length_lower_of_kraft {α : Type*} [Fintype α] (p : α → ℝ) (len : α → ℕ)
    (hp : ∀ i, 0 ≤ p i) (b : ℕ) (hbound : ∀ i, p i ≤ (1 / 2 : ℝ) ^ b)
    (hk : ∑ i, (1 / 2 : ℝ) ^ len i ≤ 1) :
    (∑ i, p i) * b + (∑ i, p i) * Real.logb 2 (∑ i, p i) ≤ ∑ i, p i * len i := by
  let g := ∑ i, p i
  have hg : 0 ≤ g := Finset.sum_nonneg (fun i _ => hp i)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hg with hz | hg
  · have hzero : ∀ i, p i = 0 := by
      intro i
      have hh := Finset.single_le_sum (s := Finset.univ) (f := p) (fun j _ => hp j) (Finset.mem_univ i)
      change p i ≤ g at hh
      linarith [hp i]
    simp [hzero]
  · have hlocal (i : α) :
        p i * (Real.log g - (len i : ℝ) * Real.log 2 + (b : ℝ) * Real.log 2) ≤
          g * (1 / 2 : ℝ) ^ len i - p i := by
      have hh := mass_log_ratio_le (hp i) hg (show 0 < (1 / 2 : ℝ) ^ len i by positivity)
      rw [log_half_pow] at hh
      by_cases hz : p i = 0
      · simp only [hz, zero_mul, sub_zero]
        exact mul_nonneg hg.le (by positivity)
      · have hl := Real.log_le_log (lt_of_le_of_ne (hp i) (Ne.symm hz)) (hbound i)
        rw [log_half_pow] at hl
        have hm := mul_le_mul_of_nonneg_left hl (hp i)
        nlinarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
    have he : (∑ i, p i * (Real.log g - (len i : ℝ) * Real.log 2 + (b : ℝ) * Real.log 2)) =
        g * Real.log g - (∑ i, p i * len i) * Real.log 2 + g * b * Real.log 2 := by
      simp_rw [mul_add, mul_sub, ← mul_assoc]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hkg := mul_le_mul_of_nonneg_left hk hg.le
    change g * Real.log g - (∑ i, p i * len i) * Real.log 2 + g * b * Real.log 2 ≤
      g * (∑ i, (1 / 2 : ℝ) ^ len i) - g at hsum
    change g * b + g * (Real.log g / Real.log 2) ≤ _
    apply (mul_le_mul_iff_left₀ hlog2).mp
    simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hlog2.ne']
    nlinarith

/-- E.4 for actual binary codewords. Kraft is proved by mathlib from prefix
freeness, and is not an assumption on the desired communication cost. -/
theorem prefix_length_lower (S : Finset (List Bool))
    (hS : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (b : ℕ)
    (hbound : ∀ s, p s ≤ (1 / 2 : ℝ) ^ b) :
    (∑ s, p s) * b + (∑ s, p s) * Real.logb 2 (∑ s, p s) ≤
      ∑ s, p s * (s.val.length : ℝ) := by
  apply length_lower_of_kraft p (fun s => s.val.length) hp b hbound
  have h := hS.finsetSum_one_div_card_pow_length_le_one
  norm_num only [Fintype.card_bool, Nat.cast_ofNat] at h
  convert h using 1
  exact Finset.sum_coe_sort S (fun w => (1 / 2 : ℝ) ^ w.length)

end
end PaperMath.PrefixCommunication
