module

public import PaperMath.Common.GraphLogs

/-! L.11–L.14. Intermediate real inequalities for the single graph. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {g : ℕ}

/-- Logarithmic comparisons used just above L.12, including the ceiling. -/
theorem HighGirth.binary_chain (h : HighGirth D g) :
    Real.logb 2 r - 2 ≤ Real.logb 2 n ∧
    (BCH.ell r:ℝ) - 3 ≤ Real.logb 2 r - 2 ∧
    (BCH.ell r:ℝ) / 2 ≤ BCH.ell r - 3 ∧ Real.logb 2 14 < 4 := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.1.pos
  have hr : (0:ℝ) < r := by exact_mod_cast h.pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (r:ℝ) ≤ (2:ℝ)^2 * n := by norm_num; exact_mod_cast h.edges
  have hc := Real.log_le_log hr he
  rw [Real.log_mul (by positivity) hn.ne',Real.log_pow] at hc
  norm_num at hc
  have hq : 32 ≤ Nat.log 2 r :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by have := h.pos; omega)).mpr h.wide
  have hu : BCH.ell r ≤ Nat.log 2 r + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_succ_log_self (by decide) r)
  have hm : (2:ℝ) ^ Nat.log 2 r ≤ r := by
    exact_mod_cast Nat.pow_log_le_self 2 (by have := h.pos; omega : r ≠ 0)
  have hs := Real.log_le_log (by positivity) hm
  rw [Real.log_pow] at hs
  have hj : (Nat.log 2 r:ℝ) ≤ Real.logb 2 r := (le_div_iff₀ hl).mpr hs
  have hf : (BCH.ell r:ℝ) ≤ (Nat.log 2 r:ℝ)+1 := by exact_mod_cast hu
  have hq' : (32:ℝ) ≤ Nat.log 2 r := by exact_mod_cast hq
  have ha := (binary_window (by have := h.large; omega : 2 ≤ r)).1
  refine ⟨?_,by linarith,by linarith,?_⟩
  · unfold Real.logb
    rw [sub_le_iff_le_add,div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
    linarith
  · have h14 := Real.log_lt_log (by norm_num : (0:ℝ) < 14) (by norm_num : (14:ℝ) < 2^4)
    rw [Real.log_pow] at h14
    norm_num at h14
    exact (div_lt_iff₀ hl).mpr h14

theorem HighGirth.equation_L14 (h : HighGirth D g) :
    let a := (BCH.ell r:ℝ)
    let z := (r:ℝ)/(20*a)
    (r:ℝ)*Real.log ((r:ℝ)+1) ≤ r*a*Real.log 2 ∧
    (r:ℝ)*a*Real.log 2 ≤ 16*(1024*a^2*Real.log 2)*z ∧
    16*(1024*a^2*Real.log 2)*z ≤ 16*L r*geometricF (rowSpace D) := by
  have hp := BCH.ell_pos h.pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_le_ell _) (Nat.cast_nonneg _)
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ (r:ℝ)*(BCH.ell r:ℝ)^2 * Real.log 2 by positivity]
  · rw [← L_eq]
    exact mul_le_mul_of_nonneg_left (h.mass_lower.trans h.geometry.1)
      (mul_nonneg (by norm_num) (L_pos h.pos).le)

end
end PaperMath.Graph
