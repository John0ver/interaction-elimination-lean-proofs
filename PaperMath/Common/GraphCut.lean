module

public import PaperMath.Common.GraphEdges

/-! L.4–L.8. The exact integer threshold and the inequalities needed for expectations, Markov and the edge count. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def Large (n : ℕ) := 14^16 ≤ n
def depth (n : ℕ) := ⌊Real.logb 14 n / 4⌋₊

theorem Large.four (h : Large n) : 4 ≤ n := le_trans (by decide : 4 ≤ 14^16) h
theorem Large.pos (h : Large n) : 0 < n := lt_of_lt_of_le (by decide) h.four

theorem Large.depth_low (h : Large n) : 4 ≤ depth n := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have hp : (14:ℝ)^((16:ℕ):ℝ) ≤ n := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show 14^16 ≤ n from h)
  have hl := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 14) hn).mpr hp
  apply Nat.le_floor
  push_cast at hl ⊢
  linarith

theorem Large.depth_le (h : Large n) : (depth n:ℝ) ≤ Real.logb 14 n / 4 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  exact Nat.floor_le (div_nonneg (Real.logb_nonneg (by norm_num) hn) (by norm_num))

theorem depth_lt (n : ℕ) : Real.logb 14 n / 4 < (depth n:ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem Large.depth_pow (h : Large n) : 14^(4*depth n) ≤ n := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have hle : (((4*depth n:ℕ)):ℝ) ≤ Real.logb 14 n := by
    push_cast
    linarith [h.depth_le]
  have h' := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 14) hn).mp hle
  rw [Real.rpow_natCast] at h'
  exact_mod_cast h'

theorem Large.half (h : Large n) : 2 * depth n ≤ n := by
  have hd : 4*depth n < 14^(4*depth n) := Nat.lt_pow_self (by decide)
  have := h.depth_pow
  omega

theorem Large.root_bound (h : Large n) : (14:ℝ)^depth n ≤ (n:ℝ)^((1:ℝ)/4) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 14) h.depth_le
  rw [Real.rpow_natCast,← mul_one_div,Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hn] at he
  exact he

theorem Large.pow_sqrt (h : Large n) : 2*14^depth n ≤ Nat.sqrt n := by
  have h2 : 2 ≤ 14^depth n := by
    have h' : 14^1 ≤ 14^depth n := Nat.pow_le_pow_right (by decide) (by have := h.depth_low; omega)
    exact le_trans (by decide) h'
  calc
    _ ≤ 14^depth n * 14^depth n := Nat.mul_le_mul_right _ h2
    _ ≤ Nat.sqrt n := by
      apply Nat.le_sqrt.mpr
      rw [← pow_add,← pow_add,show depth n + depth n + (depth n + depth n) = 4*depth n by omega]
      exact h.depth_pow

theorem Large.sqrt_half (h : Large n) : 2*Nat.sqrt n ≤ n :=
  (Nat.mul_le_mul_right (Nat.sqrt n) (Nat.le_sqrt.mpr h.four : 2 ≤ Nat.sqrt n)).trans
    (Nat.sqrt_le _)

end
end PaperMath.Graph
