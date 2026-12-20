module

public import PaperMath.Common.GraphShortCycles

/-! L.7 and L.8 with real square root, floor threshold, girth and closed walks in the same matching. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

theorem edge_bound_real (h : Large n) :
    5*(n:ℝ)/2 ≤ 4*n - Real.sqrt n - (n-1:ℝ) := by
  have hf : (4:ℝ) ≤ n := by exact_mod_cast h.four
  have hr := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hle : Real.sqrt n ≤ (n:ℝ)/2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hf),
      Real.sqrt_nonneg (n:ℝ)]
  linarith

theorem equation_L7 (h : Large n) {ω : Sample n} (hs : ω ∈ success n) :
    ∃ (E : Edges (4*n)) (g : ℕ),
      HighGirth (restrictEdges (sampleMat ω) E) g ∧
      5*(n:ℝ)/2 ≤ 4*n - Real.sqrt n - (n-1:ℝ) ∧
      4*n - Real.sqrt n - (n-1:ℝ) ≤ E.card ∧
      Real.logb 14 n / 4 < (depth n:ℝ)+1 ∧ (depth n:ℝ)+1 ≤ g := by
  have hz := (Finset.mem_filter.mp hs).2
  obtain ⟨E,hl,hc,he,hd⟩ := edge_survival h hz
  have hr := h.pos
  have hb := restrict_noBridge hc
  have hp : 0 < E.card := by unfold dense at hd; omega
  obtain ⟨g,hg,hk⟩ := hl.restrict.girth hb hp
  have hi : (depth n:ℝ)+1 ≤ g := by exact_mod_cast (show depth n+1 ≤ g from hk)
  refine ⟨E,g,⟨h,⟨hl.restrict.simple ((sample_multi ω).restrictEdges E)
    (le_trans (by decide) h.depth_low),(sample_bounded ω).restrictEdges E,hb,hd,hg⟩,
    (depth_lt n).trans_le hi⟩,edge_bound_real h,?_,depth_lt n,hi⟩
  have hsqrt : (Nat.sqrt n:ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.le_sqrt.mp le_rfl
    rw [sq]
    exact_mod_cast hsq
  have hn : 4*n+1 ≤ E.card + Nat.sqrt n + n := by omega
  have hn' : 4*(n:ℝ)+1 ≤ E.card + Nat.sqrt n + (n:ℝ) := by exact_mod_cast hn
  linarith

theorem equation_L8 (h : Large n) (ω : Sample n) :
    (Z ω:ℝ) ≤ ∑ j ∈ Finset.range (depth n), ((walks ω (j+1)).card:ℝ) ∧
    (∑ j ∈ Finset.range (depth n), ((walks ω (j+1)).card:ℝ)) ≤
      (n:ℝ) * ∑ j ∈ Finset.range (depth n), (8:ℝ)^(j+1) ∧
    (n:ℝ) * (∑ j ∈ Finset.range (depth n), (8:ℝ)^(j+1)) ≤ 8/7 * n * (8:ℝ)^depth n ∧
    (8/7:ℝ) * n * (8:ℝ)^depth n ≤ 8/7 * (n:ℝ)^(1 + Real.logb 14 8/4) ∧
    (8/7:ℝ) * (n:ℝ)^(1 + Real.logb 14 8/4) < 8/7 * (n:ℝ)^((5:ℝ)/4) := by
  refine ⟨?_,walk_sum ω _,walk_geometric n _,walk_exponents h⟩
  rw [Z,short_count,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2*(j+1))).trans
    (flags_walk ω (j+1)))

end
end PaperMath.Graph
