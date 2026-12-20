module

public import PaperMath.Common.FiniteProductLaw

@[expose] public section
namespace PaperMath
namespace FiniteCoordinateLaw
noncomputable section
open scoped Classical
variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Independent finite coordinates, allowing a different probability law at each coordinate. -/
def weight (p : ι → α → ℝ) (w : ι → α) : ℝ := ∏ i, p i (w i)
def expect (p : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ := ∑ w, weight p w * f w

omit [Fintype α] in
theorem weight_nonneg {p : ι → α → ℝ} (hp : ∀ i x, 0 ≤ p i x) (w : ι → α) :
    0 ≤ weight p w := Finset.prod_nonneg (fun i _ => hp i (w i))

theorem weight_sum {p : ι → α → ℝ} (hs : ∀ i, ∑ x, p i x = 1) :
    ∑ w, weight p w = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [hs]

theorem expect_const {p : ι → α → ℝ} (hs : ∀ i, ∑ x, p i x = 1) (c : ℝ) :
    expect p (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, weight_sum hs, one_mul]

theorem expect_nonneg {p : ι → α → ℝ} (hp : ∀ i x, 0 ≤ p i x)
    {f : (ι → α) → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ expect p f :=
  Finset.sum_nonneg (fun w _ => mul_nonneg (weight_nonneg hp w) (hf w))

theorem expect_mono {p : ι → α → ℝ} (hp : ∀ i x, 0 ≤ p i x)
    {f g : (ι → α) → ℝ} (hfg : ∀ w, f w ≤ g w) : expect p f ≤ expect p g :=
  Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hfg w) (weight_nonneg hp w))

theorem expect_add (p : ι → α → ℝ) (f g : (ι → α) → ℝ) :
    expect p (fun w => f w + g w) = expect p f + expect p g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sum {κ : Type*} [Fintype κ] (p : ι → α → ℝ) (f : κ → (ι → α) → ℝ) :
    expect p (fun w => ∑ k, f k w) = ∑ k, expect p (f k) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Coordinate marginals are the actual input laws, proved directly from finite sums. -/
theorem expect_coordinate (p : ι → α → ℝ) (hs : ∀ i, ∑ x, p i x = 1)
    (i : ι) (f : α → ℝ) : expect p (fun w => f (w i)) = ∑ x, p i x * f x := by
  let g : ι → α → ℝ := fun j x => p j x * if j = i then f x else 1
  have hpoint (w : ι → α) : weight p w * f (w i) = ∏ j, g j (w j) := by
    dsimp [g]
    rw [Finset.prod_mul_distrib]
    simp [weight]
  unfold expect
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  have hsum (j : ι) : (∑ x, g j x) = if j = i then (∑ x, p i x * f x) else 1 := by
    by_cases hj : j = i
    · subst j; simp [g]
    · simp [g, hj, hs]
  simp_rw [hsum]
  simp

/-- The finite union bound on this actual heterogeneous product law. -/
theorem union_bound {κ : Type*} [Fintype κ] (p : ι → α → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (E : κ → (ι → α) → Prop) :
    expect p (fun w => if ∃ k, E k w then 1 else 0) ≤
      ∑ k, expect p (fun w => if E k w then 1 else 0) := by
  rw [← expect_sum]
  apply expect_mono hp
  intro w
  by_cases h : ∃ k, E k w
  · obtain ⟨k, hk⟩ := h
    rw [ite_eq_left (show ∃ k, E k w from ⟨k, hk⟩)]
    have hsingle := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => if E j w then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ k)
    simpa only [ite_eq_left hk] using hsingle
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

end
end FiniteCoordinateLaw
end PaperMath
