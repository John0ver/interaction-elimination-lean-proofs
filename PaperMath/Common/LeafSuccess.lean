module

public import PaperMath.Common.LeafExponent
public import PaperMath.Common.LeafProduct

/-! The probability of a correct complete submission in a fixed
experiment, summed over its leaves and all equally likely worlds. -/
@[expose] public section
namespace PaperMath.Transcript.QueryTree
noncomputable section
open Protocol Advice
open scoped Classical
variable {ι β : Type*} [Fintype ι] {p : ι → ℝ}
  (hp : ∀ i, 1/8 ≤ p i) (hp' : ∀ i, p i ≤ 3/8)
  (tree : QueryTree ι β) {t : ℕ}

include hp hp' in
theorem leaf_success (hr : 0 < (Fintype.card ι:ℝ))
    (r : tree.Record) (ht : tree.calls r ≤ t) (x : ι → ZMod 2) :
    recordMass p (observedBits x) tree r ≤ envelope (Fintype.card ι) t *
      ∑ y, recordMass p (observedBits y) tree r := by
  have hq := uniform_likelihood hp hp' tree r x
  let N := fun i => coordinateCalls i tree r
  let F := ∏ i, (1 + (1/7:ℝ)^N i)
  have hf : 0 < F := Finset.prod_pos fun i _ => by positivity
  have hn : (∑ i, (N i:ℝ)) ≤ t := by
    rw [← Nat.cast_sum]
    exact_mod_cast (tree.counts_sum r).le.trans ht
  have hz : 0 ≤ ∑ y, recordMass p (observedBits y) tree r :=
    Finset.sum_nonneg fun _ _ =>
      recordMass_nonneg (fun i => by linarith [hp i]) (fun i => by linarith [hp' i]) _ _ _
  apply le_trans _ (mul_le_mul_of_nonneg_right (appendix_H24 N hr hn) hz)
  rw [← div_eq_inv_mul,le_div_iff₀ hf,mul_comm]
  exact hq

include hp hp' in
theorem tree_success (hr : 0 < (Fintype.card ι:ℝ))
    (score : (ι → ZMod 2) → Option β → ℝ) (hb : ∀ x v, score x v ≤ 1)
    (hu : ∀ v x y, score x v ≠ 0 → score y v ≠ 0 → x = y)
    (ht : ∀ r x, score x (tree.answer r) ≠ 0 → tree.calls r ≤ t) :
    (∑ x, tree.mean p (observedBits x) (score x)) ≤
      envelope (Fintype.card ι) t * Fintype.card (ι → ZMod 2) := by
  have h0 (y r) : 0 ≤ recordMass p (observedBits y) tree r :=
    recordMass_nonneg (fun i => by linarith [hp i]) (fun i => by linarith [hp' i]) _ _ _
  have leaf (r : tree.Record) :
      (∑ x, recordMass p (observedBits x) tree r * score x (tree.answer r)) ≤
        envelope (Fintype.card ι) t * ∑ y, recordMass p (observedBits y) tree r := by
    by_cases hv : ∃ x, score x (tree.answer r) ≠ 0
    · obtain ⟨x,hx⟩ := hv
      rw [Finset.sum_eq_single x]
      · exact (mul_le_of_le_one_right (h0 _ _) (hb _ _)).trans
          (tree.leaf_success hp hp' hr r (ht r x hx) x)
      · intro y _ hy
        have h : score y (tree.answer r) = 0 := by
          by_contra hn
          exact hy (hu _ y x hn hx)
        rw [h,mul_zero]
      · simp
    · push Not at hv
      simp only [hv,mul_zero,Finset.sum_const_zero]
      exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun y _ => h0 y r)
  unfold mean expect
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum (fun r _ => leaf r))
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [recordMass_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact le_rfl

end
end PaperMath.Transcript.QueryTree
