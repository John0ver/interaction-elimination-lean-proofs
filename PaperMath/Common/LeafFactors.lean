module

public import PaperMath.Common.LeafSuccess

/-! H.24. Positive likelihood factors at an individual finite leaf, with the coordinatewise odds estimate for every pair of bit values. -/
@[expose] public section
namespace PaperMath.Transcript.QueryTree
noncomputable section
open scoped Classical
open Protocol Observation Advice
variable {ι β : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 1/8 ≤ p i) (hp' : ∀ i, p i ≤ 3/8)
  (tree : QueryTree ι β) (r : tree.Record)


def posteriorAt (p : ι → ℝ) (tree : QueryTree ι β) (r : tree.Record) (x : ι → ZMod 2) :=
  recordMass p (observedBits x) tree r / ∑ y, recordMass p (observedBits y) tree r

def coordinateAt (p : ι → ℝ) (tree : QueryTree ι β) (r : tree.Record) (i : ι) (b : ZMod 2) :=
  ∑ x : ι → ZMod 2, if x i = b then posteriorAt p tree r x else 0

include hp hp'

theorem positive_factors :
    ∃ q : ι → ZMod 2 → ℝ, (∀ i b, 0 < q i b) ∧
      (∀ i a b, (1/7:ℝ)^coordinateCalls i tree r * q i a ≤ q i b) ∧
      ∀ x, recordMass p (observedBits x) tree r = ∏ i, q i (x i) := by
  induction tree with
  | terminal v =>
    refine ⟨fun _ _ => 1,fun _ _ => zero_lt_one,?_,fun x => ?_⟩
    · intro i a b; simp [coordinateCalls]
    · simp [recordMass]
  | query j next ih =>
    obtain ⟨q,hq,hl,hf⟩ := ih r.1 r.2
    let s (i : ι) (b : ZMod 2) :=
      if i = j then responseMass (p i) (decide (b ≠ 0)) r.1 else 1
    have hpos (i b) : 0 < s i b := by
      unfold s
      split
      · exact responseMass_pos (by linarith [hp i]) (by linarith [hp' i]) _ _
      · exact zero_lt_one
    refine ⟨fun i b => s i b * q i b,fun i b => mul_pos (hpos i b) (hq i b),?_,?_⟩
    · intro i a b
      have hs : (1/7:ℝ)^(if j = i then 1 else 0 : ℕ) * s i a ≤ s i b := by
        by_cases hij : i = j
        · subst j
          have h := responseMass_likelihood (hp i) (hp' i) (decide (a ≠ 0)) (decide (b ≠ 0)) r.1
          simp only [s,↓reduceIte]
          split at h
          · rw [pow_zero,one_mul] at h
            have ha := (hpos i a).le
            simp only [s,↓reduceIte] at ha
            exact (mul_le_of_le_one_left ha (by norm_num)).trans h
          · exact h
        · simp [s,hij,Ne.symm hij]
      rw [coordinateCalls,pow_add,mul_mul_mul_comm]
      exact mul_le_mul hs (hl i a b) (mul_nonneg (by positivity) (hq _ _).le) (hpos _ _).le
    · intro x
      rw [recordMass,hf,Finset.prod_mul_distrib]
      simp [s,observedBits]

end
end PaperMath.Transcript.QueryTree
