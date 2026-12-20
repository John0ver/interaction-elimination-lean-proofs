module

public import PaperMath.Common.GraphScale
public import PaperMath.Common.GraphTuning

/-! L.30. Uniform geometric tail at the graph girth. The finite truncation suffices since no circuit uses more than r edges. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {g : ℕ}

def ratio (δ : ℝ) := 16*Real.sqrt (qbar δ)

theorem ratio_nonneg (δ : ℝ) : 0 ≤ ratio δ := by unfold ratio; positivity

theorem ratio_small {δ : ℝ} (hd : 0 < δ) (he : δ ≤ 1/8) : ratio δ ≤ 1/(2:ℝ)^61 ∧ 1/(2:ℝ)^61 < 1/(2:ℝ)^60 := by
  have hq : qbar δ ≤ 1/(2:ℝ)^130 := by
    have hq' : (3:ℝ) ≤ Correction.precision δ := by exact_mod_cast (Correction.precision_spec hd he).1
    apply one_div_le_one_div_of_le (by positivity)
    unfold invRate
    linarith
  have hb := Real.sqrt_le_iff.mpr (show 0 ≤ 1/(2:ℝ)^65 ∧ qbar δ ≤ (1/(2:ℝ)^65)^2 from
    ⟨by positivity,by norm_num at hq ⊢; exact hq⟩)
  unfold ratio
  exact ⟨by linarith,by norm_num⟩

theorem geometric_tail {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) (g k : ℕ) :
    (∑ i ∈ Finset.range k, x^(g+i)) ≤ 2*x^g := by
  have hp : 0 ≤ ∑ i ∈ Finset.range k, x^i := Finset.sum_nonneg fun i _ => by positivity
  have h : (∑ i ∈ Finset.range k, x^i) ≤ 2 := by
    have he := geom_sum_mul x k
    nlinarith [pow_nonneg hx k]
  simp only [pow_add,← Finset.mul_sum]
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem HighGirth.vertex_power (h : HighGirth D g) : (n:ℝ) < (2:ℝ)^(16*g) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.1.pos
  have hl : Real.logb 14 n < ((4*g:ℕ):ℝ) := by push_cast; linarith [h.2.2]
  have hp := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<14) hn).mp hl
  rw [Real.rpow_natCast] at hp
  apply hp.trans_le
  calc
    _ ≤ ((2:ℝ)^4)^(4*g) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := by rw [← pow_mul,show 4*(4*g) = 16*g by omega]

theorem HighGirth.power_tail (h : HighGirth D g) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ 1/(2:ℝ)^60) :
    2*n*x^g ≤ 2*(n:ℝ)^((-11:ℝ)/4) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.1.pos
  have hk : (n:ℝ)^((15:ℝ)/4) ≤ (2:ℝ)^(60*g) := by
    apply (Real.rpow_le_rpow hn.le h.vertex_power.le (by norm_num : (0:ℝ) ≤ 15/4)).trans
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),← Real.rpow_natCast (2:ℝ) (60*g)]
    push_cast
    exact le_of_eq (congrArg (fun t : ℝ => (2:ℝ)^t) (by ring))
  have he : x^g ≤ (n:ℝ)^(-(15/4:ℝ)) := by
    apply (pow_le_pow_left₀ hx hu g).trans
    rw [div_pow,one_pow,← pow_mul,Real.rpow_neg hn.le,one_div]
    exact inv_anti₀ (by positivity) hk
  calc
    _ ≤ 2*n*(n:ℝ)^(-(15/4:ℝ)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [mul_assoc]
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn]
      norm_num

theorem Large.tail_lt (h : Large n) : 2*(n:ℝ)^((-11:ℝ)/4) < 1/32 := by
  have hn : (64:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 64 < 14^16) h)
  have h1 : (1:ℝ) ≤ n := by linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-11:ℝ)/4 ≤ -1)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.rpow_neg_one,← div_eq_mul_inv,div_lt_iff₀ (by linarith)]
  linarith

end
end PaperMath.Graph
