module

public import PaperMath.Common.GraphLesson

/-! L.10 and L.15. Replace log(r+1) with log r for the confidence and label length. The weighted proposal term is estimated separately with the displayed constant 1024. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {g : ℕ} {γ : ℝ}

theorem binary_window (hr : 2 ≤ r) :
    Real.logb 2 r ≤ BCH.ell r ∧ (BCH.ell r:ℝ) ≤ 4 * Real.logb 2 r := by
  have h1 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · apply le_trans _ (ell_log r)
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (le_add_of_nonneg_right zero_le_one)) h2.le
  · rw [BCH.ell_eq]
    apply (ceil_logb_two_le_double (by omega : 1 ≤ r)).trans
    have hl := Real.log_le_log (by positivity : (0:ℝ) < (r:ℝ)+1)
      (by nlinarith : (r:ℝ)+1 ≤ (r:ℝ)^2)
    rw [Real.log_pow] at hl
    norm_num at hl
    unfold Real.logb
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) h2.le

theorem HighGirth.log_bounds (h : HighGirth D g) (P : Boundary D g) :
    1024 * Real.logb 2 r ^ 2 * Real.log 2 ≤ L r ∧
    L r ≤ 16384 * Real.logb 2 r ^ 2 * Real.log 2 ∧
    (P.bits:ℝ) ≤ 64 * Real.logb 2 r ^ 2 := by
  obtain ⟨ha,hb⟩ := binary_window (by have := h.large; omega : 2 ≤ r)
  have hl : 0 ≤ Real.logb 2 r :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast h.pos)
  have he := Nat.cast_nonneg (α := ℝ) (BCH.ell r)
  have hp : (P.bits:ℝ) ≤ 4*(BCH.ell r:ℝ)^2 := by exact_mod_cast h.size P
  rw [L_eq]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num)),
    mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num)),?_⟩ <;> nlinarith

theorem price_proposal (hr : 1 ≤ r) (hγ : 0 < γ) :
    γ*price r*((r:ℝ)*Real.log ((r:ℝ)+1)) ≤
      γ*r*Real.log 2/(1024*BCH.ell r) := by
  have hp := BCH.ell_pos hr
  have hh := mul_le_mul_of_nonneg_left (log_le_ell r)
    (show 0 ≤ γ*price r*(r:ℝ) from mul_nonneg (mul_pos hγ (price_pos hr)).le (Nat.cast_nonneg _))
  rw [mul_assoc (γ*price r)] at hh
  apply hh.trans
  apply le_of_eq
  simp only [price,β,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

end
end PaperMath.Graph
