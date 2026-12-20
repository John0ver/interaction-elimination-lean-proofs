module

public import PaperMath.Common.FiniteProductLaw

@[expose] public section
namespace PaperMath
namespace FiniteKernelLaw
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]

/-- A finite first draw followed by a candidate-dependent finite fresh draw. -/
def weight (p : α → ℝ) (k : ∀ a, β a → ℝ) (u : Σ a, β a) : ℝ := p u.1 * k u.1 u.2

omit [Fintype α] [∀ a, Fintype (β a)] in
theorem weight_nonneg {p : α → ℝ} {k : ∀ a, β a → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hk : ∀ a b, 0 ≤ k a b) (u : Σ a, β a) :
    0 ≤ weight p k u := mul_nonneg (hp u.1) (hk u.1 u.2)

theorem weight_sum {p : α → ℝ} {k : ∀ a, β a → ℝ}
    (hp : ∑ a, p a = 1) (hk : ∀ a, ∑ b, k a b = 1) :
    ∑ u, weight p k u = 1 := by
  simp only [weight, Fintype.sum_sigma, ← Finset.mul_sum, hk, mul_one, hp]

theorem expect_sigma (p : α → ℝ) (k : ∀ a, β a → ℝ) (f : (Σ a, β a) → ℝ) :
    (∑ u, weight p k u * f u) = ∑ a, p a * ∑ b, k a b * f ⟨a, b⟩ := by
  simp only [weight, Fintype.sum_sigma, Finset.mul_sum, mul_assoc]

end
end FiniteKernelLaw
end PaperMath
