module

public import PaperMath.Common.LeafFactors

/-! H.24. For the uniform input prior, the leaf posterior is the product of its actual marginals. Bound each marginal and then the full answer probability. -/
@[expose] public section
namespace PaperMath.Transcript.QueryTree
noncomputable section
open scoped Classical
open Protocol Observation Advice
variable {ι β : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 1/8 ≤ p i) (hp' : ∀ i, p i ≤ 3/8)
  (tree : QueryTree ι β) (r : tree.Record)

include hp hp'

theorem normalized_factors :
    ∃ w : ι → ZMod 2 → ℝ, (∀ i b, 0 < w i b) ∧
      (∀ i, ∑ b, w i b = 1) ∧
      (∀ i a, w i a ≤ 1 - (1/7:ℝ)^coordinateCalls i tree r/2) ∧
      ∀ x, posteriorAt p tree r x = ∏ i, w i (x i) := by
  obtain ⟨q,hq,hl,hf⟩ := positive_factors hp hp' tree r
  let Z i := ∑ b, q i b
  have hZ (i) : 0 < Z i := Finset.sum_pos (fun b _ => hq i b) Finset.univ_nonempty
  let w i b := q i b / Z i
  have hw (i) : ∑ b, w i b = 1 := by
    unfold w
    rw [← Finset.sum_div]
    exact div_self (hZ i).ne'
  refine ⟨w,fun i b => div_pos (hq i b) (hZ i),hw,?_,?_⟩
  · intro i a
    let n := coordinateCalls i tree r
    have ha (b : ZMod 2) : (1/7:ℝ)^(if a = b then 0 else n) * w i a ≤ w i b := by
      split
      · rename_i h; rw [h,pow_zero,one_mul]
      · unfold w
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hl i a b) (hZ i).le
    have hs := Finset.sum_le_sum (s := Finset.univ) fun b _ => ha b
    rw [← Finset.sum_mul,binary_sum,hw] at hs
    refine le_trans ?_ (Advice.point n)
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact hs
  · intro x
    unfold posteriorAt w Z
    simp_rw [hf]
    rw [Finset.prod_div_distrib,Fintype.prod_sum]

theorem marginal_law :
    (∀ x, posteriorAt p tree r x = ∏ i, coordinateAt p tree r i (x i)) ∧
    (∀ i, ∑ b, coordinateAt p tree r i b = 1) ∧
    ∀ i b, 0 < coordinateAt p tree r i b ∧
      coordinateAt p tree r i b ≤ 1 - (1/7:ℝ)^coordinateCalls i tree r / 2 := by
  obtain ⟨w,hp₁,hw,hb,hf⟩ := normalized_factors hp hp' tree r
  have he (i : ι) (b : ZMod 2) : coordinateAt p tree r i b = w i b := by
    let g (j : ι) (u : ZMod 2) := (if j = i then if u = b then (1:ℝ) else 0 else 1) * w j u
    have hc (x : ι → ZMod 2) :
        (if x i = b then posteriorAt p tree r x else 0) = ∏ j, g j (x j) := by
      simp only [hf,g,Finset.prod_mul_distrib]
      simp
    unfold coordinateAt
    simp_rw [hc]
    rw [← Fintype.prod_sum,Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hj
      simpa [g,hj] using hw j
    · simp
  simp_rw [he]
  exact ⟨hf,hw,fun i b => ⟨hp₁ i b,hb i b⟩⟩

theorem posterior_H24 (x : ι → ZMod 2) {t : ℝ}
    (hr : 0 < (Fintype.card ι:ℝ)) (ht : (calls tree r : ℝ) ≤ t) :
    posteriorAt p tree r x ≤
      ∏ i, (1 - (1/7:ℝ)^coordinateCalls i tree r/2) ∧
    (∏ i, (1 - (1/7:ℝ)^coordinateCalls i tree r/2)) ≤
      Real.exp (-(∑ i, (1/7:ℝ)^coordinateCalls i tree r)/2) ∧
    Real.exp (-(∑ i, (1/7:ℝ)^coordinateCalls i tree r)/2) ≤ envelope (Fintype.card ι) t := by
  have h := marginal_law hp hp' tree r
  let N := fun i => coordinateCalls i tree r
  have hn : (∑ i, (N i:ℝ)) ≤ t := by
    rw [← Nat.cast_sum,counts_sum]
    exact ht
  rw [h.1 x]
  exact ⟨Finset.prod_le_prod₀ (fun i _ => (h.2.2 i (x i)).1.le)
    (fun i _ => (h.2.2 i (x i)).2),second_factor N,Real.exp_le_exp.mpr
      (by rw [neg_div]; exact neg_le_neg (third_factor N hr hn))⟩

end
end PaperMath.Transcript.QueryTree
