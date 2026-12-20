module

public import PaperMath.Common.GraphAmbiguity

/-! L.29–L.30. Half-cycle probability and the complete convergent tail, including the displayed strict endpoint. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {g : ℕ} {p : Fin r → ℝ} {δ : ℝ}

theorem Noise.half_cycle (hp : Noise p) (δ : ℝ) (C : Edges r) :
    prob (flips p (samples δ)) (fun w => Heavy (supp (errorWord w)) C) ≤
      2^C.card*(qbar δ)^((C.card:ℝ)/2) := by
  apply (hp.heavy δ C).trans_eq
  rw [mul_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (qbar_pos δ).le,
    show 1 / (2:ℝ) * C.card = (C.card:ℝ)/2 by ring]

theorem HighGirth.log_sixteen (h : HighGirth D g) :
    Real.logb 2 n / 16 < (g:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.1.pos
  have he := Real.log_lt_log hn h.vertex_power
  rw [Real.log_pow] at he
  push_cast at he
  rw [div_lt_iff₀ (by norm_num)]
  exact (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr (by linarith)

/-- The infinite sum displayed in L.29 is the limit of the shifted
geometric series, and bounds the finite union over circuit lengths. -/
theorem shifted_series {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) (g : ℕ) :
    HasSum (fun j : ℕ => x^(g+j)) (x^g * (1-x)⁻¹) ∧
    ∑' j : ℕ, x^(g+j) ≤ 2*x^g := by
  have hs : HasSum (fun j : ℕ => x^(g+j)) (x^g * (1-x)⁻¹) := by
    simpa only [pow_add] using (hasSum_geometric_of_lt_one hx (by linarith)).mul_left (x^g)
  refine ⟨hs,?_⟩
  rw [hs.tsum_eq,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← one_div,div_le_iff₀ (by linarith)]
  linarith

theorem equations_L29_L30 (h : HighGirth D g) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8) :
    let z := (n:ℝ) * ∑' j : ℕ, (16*Real.sqrt (qbar δ))^(g+j)
    prob (flips p (samples δ)) (fun w => Ambiguous D (errorWord w)) ≤ z ∧
    z ≤ 2*(n:ℝ)^((-11:ℝ)/4) ∧ 2*(n:ℝ)^((-11:ℝ)/4) < 1/32 := by
  have hn := ratio_nonneg δ
  have hr := (ratio_small hd he).1.trans (ratio_small hd he).2.le
  obtain ⟨hs,hu⟩ := shifted_series hn (hr.trans (by norm_num)) g
  have hm := hs.summable.sum_le_tsum (Finset.range (r+1))
    (fun i _ => pow_nonneg hn (g+i))
  refine ⟨(kernel_series h hp δ).trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)),
    ?_,h.1.tail_lt⟩
  apply (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)).trans
  rw [← mul_assoc,mul_comm _ (2:ℝ)]
  exact h.power_tail hn hr

end
end PaperMath.Graph
