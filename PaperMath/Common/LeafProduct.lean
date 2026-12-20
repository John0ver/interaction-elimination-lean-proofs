module

public import PaperMath.Common.UninformedTransfer

/-! Likelihood of one complete record in a fixed query tree.
For a uniform prior the normalizing sum factors as well. No
conditioning on eventual success or termination is involved. -/
@[expose] public section
namespace PaperMath.Transcript.QueryTree
noncomputable section
open Protocol Observation
open scoped Classical
variable {ι β : Type*} [Fintype ι] {p : ι → ℝ}

theorem counts_sum (tree : QueryTree ι β) (r : tree.Record) :
    (∑ i, coordinateCalls i tree r) = calls tree r := by
  induction tree with
  | terminal x => simp [coordinateCalls,calls]
  | query i next ih =>
    simp only [coordinateCalls,calls,Finset.sum_add_distrib,ih r.1 r.2]
    simp

theorem leaf_factors (p : ι → ℝ) (tree : QueryTree ι β) (r : tree.Record) :
    ∃ q : ι → ZMod 2 → ℝ, ∀ x, recordMass p (observedBits x) tree r = ∏ i, q i (x i) := by
  induction tree with
  | terminal x => exact ⟨fun _ _ => 1,fun _ => by simp [recordMass]⟩
  | query j next ih =>
    obtain ⟨q,hq⟩ := ih r.1 r.2
    refine ⟨fun i v => (if i = j then responseMass (p i) (decide (v ≠ 0)) r.1 else 1)
      * q i v,fun x => ?_⟩
    rw [recordMass,hq,Finset.prod_mul_distrib]
    simp [observedBits]

theorem leaf_posterior (p : ι → ℝ) (tree : QueryTree ι β) (r : tree.Record) :
    ∃ q : ι → ZMod 2 → ℝ, ∀ x,
      recordMass p (observedBits x) tree r /
        (∑ y, recordMass p (observedBits y) tree r) =
        ∏ i, q i (x i) / ∑ v, q i v := by
  obtain ⟨q,hq⟩ := leaf_factors p tree r
  refine ⟨q,fun x => ?_⟩
  simp_rw [hq]
  rw [Finset.prod_div_distrib,Fintype.prod_sum]

theorem binary_sum (v : ZMod 2) (n : ℕ) :
    (∑ u : ZMod 2, (1/7:ℝ)^(if v = u then 0 else n)) = 1 + (1/7:ℝ)^n := by
  have h (u : ZMod 2) :
      (1/7:ℝ)^(if v = u then 0 else n) =
      (if v = u then 1 - (1/7:ℝ)^n else 0) + (1/7:ℝ)^n := by
    split <;> simp
  simp_rw [h]
  simp [Finset.sum_add_distrib,ZMod.card]
  ring

theorem uniform_likelihood (hp : ∀ i, 1/8 ≤ p i) (hp' : ∀ i, p i ≤ 3/8)
    (tree : QueryTree ι β) (r : tree.Record) (x : ι → ZMod 2) :
    (∏ i, (1 + (1/7:ℝ)^coordinateCalls i tree r)) *
        recordMass p (observedBits x) tree r ≤ ∑ y, recordMass p (observedBits y) tree r := by
  let q (i : ι) (v : ZMod 2) := (1/7:ℝ)^(if x i = v then 0 else coordinateCalls i tree r)
  have e (i : ι) : 1 + (1/7:ℝ)^coordinateCalls i tree r = ∑ v, q i v :=
    (binary_sum (x i) _).symm
  simp_rw [e]
  rw [Fintype.prod_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  have ht := recordMass_likelihood hp hp' (observedBits x) (observedBits y) tree r
  rw [differingCalls_eq_sum,← Finset.prod_pow_eq_pow_sum] at ht
  simpa only [q,observedBits_eq_iff] using ht

end
end PaperMath.Transcript.QueryTree
