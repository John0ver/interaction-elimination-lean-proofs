module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic

/-! Mathematical label lengths for the translate cover in D.1 (final PDF p.39).
The additive constant is made explicit as 3. No computational claim is made.
-/

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

/-- Absorb the covering ceiling into a factor 4, including r = 0. -/
theorem translate_cover_card_le_four (r M c : ℕ) (hc : 1 ≤ c) (hcr : c ≤ 2 ^ r)
    (hM : M ≤ Nat.ceil (((r : ℝ) * Real.log 2 + 1) * 2 * (2 : ℝ) ^ r / (c : ℝ))) :
    (M : ℝ) ≤ 4 * ((r : ℝ) + 1) * (2 : ℝ) ^ r / (c : ℝ) := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hcN : (c : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hcr
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlogr : (r : ℝ) * Real.log 2 + 1 ≤ (r : ℝ) + 1 := by nlinarith
  have hA0 : 0 ≤ ((r : ℝ) * Real.log 2 + 1) * 2 * (2 : ℝ) ^ r / (c : ℝ) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hceil := Nat.ceil_lt_add_one hA0
  have hMreal : (M : ℝ) ≤ Nat.ceil (((r : ℝ) * Real.log 2 + 1) * 2 * (2 : ℝ) ^ r / (c : ℝ)) := by
    exact_mod_cast hM
  have hA : ((r : ℝ) * Real.log 2 + 1) * 2 * (2 : ℝ) ^ r / (c : ℝ) ≤
      2 * ((r : ℝ) + 1) * (2 : ℝ) ^ r / (c : ℝ) := by
    apply (div_le_div_iff_of_pos_right hcpos).mpr
    nlinarith [mul_le_mul_of_nonneg_right hlogr (by positivity : 0 ≤ 2 * (2 : ℝ) ^ r)]
  have hratio : 1 ≤ ((r : ℝ) + 1) * (2 : ℝ) ^ r / (c : ℝ) := by
    apply (le_div_iff₀ hcpos).mpr
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]
  calc
    (M : ℝ) ≤ 2 * ((r : ℝ) + 1) * (2 : ℝ) ^ r / (c : ℝ) + 1 := by linarith
    _ = 2 * (((r : ℝ) + 1) * (2 : ℝ) ^ r / (c : ℝ)) + 1 := by ring
    _ ≤ 4 * (((r : ℝ) + 1) * (2 : ℝ) ^ r / (c : ℝ)) := by linarith
    _ = _ := by ring

/-- The D.1 covering index uses at most deficit + log₂(r+1) + 3 bits.
Both the zero-dimensional case and M = 0 or 1 are included. -/
theorem translate_cover_bits_le (r M c : ℕ) (hc : 1 ≤ c) (hcr : c ≤ 2 ^ r)
    (hM : M ≤ Nat.ceil (((r : ℝ) * Real.log 2 + 1) * 2 * (2 : ℝ) ^ r / (c : ℝ))) :
    (Nat.ceil (Real.logb 2 (M : ℝ)) : ℝ) ≤
      (r : ℝ) - Real.logb 2 (c : ℝ) + Real.logb 2 ((r : ℝ) + 1) + 3 := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hcrlog : Real.logb 2 (c : ℝ) ≤ (r : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcpos
      (by exact_mod_cast hcr : (c : ℝ) ≤ (2 : ℝ) ^ r)
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] using h
  have hrlog : 0 ≤ Real.logb 2 ((r : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg r))
  by_cases hzero : M = 0
  · subst M
    simp only [Nat.cast_zero, Real.logb_zero, Nat.ceil_zero]
    linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hMone : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hzero)
  have hlogM : 0 ≤ Real.logb 2 (M : ℝ) := Real.logb_nonneg (by norm_num) hMone
  have hceil := Nat.ceil_lt_add_one hlogM
  have hMbound := translate_cover_card_le_four r M c hc hcr hM
  have hlogbound := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hMpos hMbound
  have hfour : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hexpand : Real.logb 2 (4 * ((r : ℝ) + 1) * (2 : ℝ) ^ r / (c : ℝ)) =
      (r : ℝ) - Real.logb 2 (c : ℝ) + Real.logb 2 ((r : ℝ) + 1) + 2 := by
    rw [Real.logb_div (by positivity) hcpos.ne',
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity), hfour, Real.logb_pow]
    norm_num
    ring
  rw [hexpand] at hlogbound
  linarith

/-- At most 2^B indices admit distinct length-B binary labels. -/
theorem exists_binary_labels (M B : ℕ) (hM : M ≤ 2 ^ B) :
    Nonempty (Fin M ↪ (Fin B → ZMod 2)) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Fintype.card_fun, ZMod.card] using hM

/-- Ceiling log₂ labels exist, including the empty and singleton index sets. -/
theorem exists_binary_labels_ceil_logb (M : ℕ) :
    Nonempty (Fin M ↪ (Fin (Nat.ceil (Real.logb 2 (M : ℝ))) → ZMod 2)) := by
  apply exists_binary_labels
  rw [show Nat.ceil (Real.logb 2 (M : ℝ)) = Nat.clog 2 M from Real.natCeil_logb_natCast 2 M]
  exact Nat.le_pow_clog (by norm_num) M

theorem zero_one_index_labels :
    Nat.ceil (Real.logb 2 (0 : ℝ)) = 0 ∧ Nat.ceil (Real.logb 2 (1 : ℝ)) = 0 ∧
    Nonempty (Fin 0 ↪ (Fin 0 → ZMod 2)) ∧ Nonempty (Fin 1 ↪ (Fin 0 → ZMod 2)) := by
  refine ⟨by simp, by simp, exists_binary_labels 0 0 (by norm_num),
    exists_binary_labels 1 0 (by norm_num)⟩

/-- The real-valued bit bound together with an actual fixed-length label embedding. -/
theorem translate_cover_binary_encoding (r M c : ℕ) (hc : 1 ≤ c) (hcr : c ≤ 2 ^ r)
    (hM : M ≤ Nat.ceil (((r : ℝ) * Real.log 2 + 1) * 2 * (2 : ℝ) ^ r / (c : ℝ))) :
    ∃ B : ℕ, Nonempty (Fin M ↪ (Fin B → ZMod 2)) ∧
      (B : ℝ) ≤ (r : ℝ) - Real.logb 2 (c : ℝ) + Real.logb 2 ((r : ℝ) + 1) + 3 :=
  ⟨_, exists_binary_labels_ceil_logb M, translate_cover_bits_le r M c hc hcr hM⟩

end
end PaperMath
