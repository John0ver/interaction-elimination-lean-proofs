module

public import PaperMath.Common.FiniteEntropy
public import Mathlib.Algebra.BigOperators.Field

/-! Actual finite marginals and conditional laws. No independence hypothesis
is used in these identities; zero-probability conditioning values have zero law. -/

@[expose] public section
namespace PaperMath
namespace FiniteConditioning
noncomputable section
open scoped Classical
variable {Ω α β : Type*} [Fintype Ω]

def marginal (p : Ω → ℝ) (f : Ω → α) (a : α) : ℝ :=
  ∑ ω, if f ω = a then p ω else 0

def conditional (p : Ω → ℝ) (f : Ω → α) (g : Ω → β) (a : α) (b : β) : ℝ :=
  marginal p (fun ω => (f ω, g ω)) (a, b) / marginal p f a

theorem marginal_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → α) (a : α) :
    0 ≤ marginal p f a := by
  unfold marginal
  exact Finset.sum_nonneg (fun ω _ => by split_ifs; exact hp ω; exact le_refl _)

theorem marginal_sum [Fintype α] (p : Ω → ℝ) (f : Ω → α) :
    ∑ a, marginal p f a = ∑ ω, p ω := by
  unfold marginal
  rw [Finset.sum_comm]
  simp

theorem marginal_expect [Fintype α] (p : Ω → ℝ) (f : Ω → α) (v : α → ℝ) :
    (∑ a, marginal p f a * v a) = ∑ ω, p ω * v (f ω) := by
  unfold marginal
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp

theorem mass_le_marginal {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → α) (ω : Ω) :
    p ω ≤ marginal p f (f ω) := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun z => if f z = f ω then p z else 0)
    (fun z _ => by split_ifs; exact hp z; exact le_refl _) (Finset.mem_univ ω)
  simpa only [marginal, ite_true] using h

theorem joint_row_sum [Fintype β] (p : Ω → ℝ) (f : Ω → α) (g : Ω → β) (a : α) :
    (∑ b, marginal p (fun ω => (f ω, g ω)) (a, b)) = marginal p f a := by
  unfold marginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : f ω = a <;> simp [h]

theorem joint_le_marginal [Fintype β] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → β) (a : α) (b : β) :
    marginal p (fun ω => (f ω, g ω)) (a, b) ≤ marginal p f a := by
  rw [← joint_row_sum p f g a]
  exact Finset.single_le_sum (fun z _ => marginal_nonneg hp _ _) (Finset.mem_univ b)

theorem conditional_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → β) (a : α) (b : β) : 0 ≤ conditional p f g a b :=
  div_nonneg (marginal_nonneg hp _ _) (marginal_nonneg hp _ _)

theorem conditional_sum [Fintype β] (p : Ω → ℝ) (f : Ω → α) (g : Ω → β)
    (a : α) (ha : marginal p f a ≠ 0) : ∑ b, conditional p f g a b = 1 := by
  simp only [conditional, ← Finset.sum_div, joint_row_sum, div_self ha]

theorem marginal_mul_conditional [Fintype β] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → β) (a : α) (b : β) :
    marginal p f a * conditional p f g a b = marginal p (fun ω => (f ω, g ω)) (a, b) := by
  by_cases ha : marginal p f a = 0
  · have hz : marginal p (fun ω => (f ω, g ω)) (a, b) = 0 :=
      le_antisymm (by simpa only [ha] using joint_le_marginal hp f g a b)
        (marginal_nonneg hp _ _)
    simp [ha, hz]
  · unfold conditional
    field_simp

theorem conditional_expect [Fintype α] [Fintype β] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (f : Ω → α) (g : Ω → β) (v : α → β → ℝ) :
    (∑ a, marginal p f a * ∑ b, conditional p f g a b * v a b) =
      ∑ ω, p ω * v (f ω) (g ω) := by
  simp only [Finset.mul_sum, ← mul_assoc, marginal_mul_conditional hp]
  have h := marginal_expect p (fun ω => (f ω, g ω)) (fun ab => v ab.1 ab.2)
  simpa only [Fintype.sum_prod_type] using h

/-- Entropy is the expectation of marginal self-information, proved by grouping
the original atoms. This also works before normalization. -/
theorem entropy_marginal [Fintype α] (p : Ω → ℝ) (f : Ω → α) :
    finiteEntropy (marginal p f) = ∑ ω, p ω * (-Real.log (marginal p f (f ω))) := by
  rw [← marginal_expect p f (fun a => -Real.log (marginal p f a))]
  unfold finiteEntropy
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.negMulLog]
  ring

/-- Equal fibers give equal marginal entropies, even when the target types differ. -/
theorem entropy_eq_of_fibers [Fintype α] [Fintype β]
    (p : Ω → ℝ) (f : Ω → α) (g : Ω → β)
    (hfg : ∀ ω z, f ω = f z ↔ g ω = g z) :
    finiteEntropy (marginal p f) = finiteEntropy (marginal p g) := by
  rw [entropy_marginal, entropy_marginal]
  apply Finset.sum_congr rfl
  intro ω _
  congr 3
  unfold marginal
  apply Finset.sum_congr rfl
  intro z _
  simp only [hfg]

private theorem mul_negMulLog_div (a b : ℝ) (hb : b ≠ 0) :
    b * Real.negMulLog (a / b) = Real.negMulLog a + a * Real.log b := by
  by_cases ha : a = 0
  · simp [ha]
  rw [Real.negMulLog, Real.negMulLog, Real.log_div ha hb]
  field_simp
  ring

theorem conditional_entropy_term [Fintype β] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → β) (a : α) (b : β) :
    marginal p f a * Real.negMulLog (conditional p f g a b) =
      Real.negMulLog (marginal p (fun ω => (f ω, g ω)) (a, b)) +
        marginal p (fun ω => (f ω, g ω)) (a, b) * Real.log (marginal p f a) := by
  by_cases ha : marginal p f a = 0
  · have hz : marginal p (fun ω => (f ω, g ω)) (a, b) = 0 :=
      le_antisymm (by simpa only [ha] using joint_le_marginal hp f g a b)
        (marginal_nonneg hp _ _)
    simp [conditional, ha, hz]
  · exact mul_negMulLog_div _ _ ha

/-- The finite conditional-entropy chain identity, including null contexts. -/
theorem conditional_entropy_identity [Fintype α] [Fintype β] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (f : Ω → α) (g : Ω → β) :
    (∑ a, marginal p f a * finiteEntropy (conditional p f g a)) =
      finiteEntropy (marginal p (fun ω => (f ω, g ω))) - finiteEntropy (marginal p f) := by
  have hm : (∑ a, marginal p f a * Real.log (marginal p f a)) =
      -finiteEntropy (marginal p f) := by
    simp only [finiteEntropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
  calc
    _ = ∑ a, ∑ b,
        (Real.negMulLog (marginal p (fun ω => (f ω, g ω)) (a, b)) +
          marginal p (fun ω => (f ω, g ω)) (a, b) * Real.log (marginal p f a)) := by
      simp only [finiteEntropy, Finset.mul_sum, conditional_entropy_term hp]
    _ = finiteEntropy (marginal p (fun ω => (f ω, g ω))) +
        ∑ a, marginal p f a * Real.log (marginal p f a) := by
      simp only [finiteEntropy, Fintype.sum_prod_type, Finset.sum_add_distrib,
        ← Finset.sum_mul, joint_row_sum]
    _ = _ := by rw [hm]; ring

theorem conditional_le_one [Fintype β] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → β) (a : α) (b : β) : conditional p f g a b ≤ 1 := by
  by_cases ha : marginal p f a = 0
  · simp [conditional, ha]
  · have hapos : 0 < marginal p f a := lt_of_le_of_ne (marginal_nonneg hp f a) (Ne.symm ha)
    exact (div_le_one hapos).mpr (joint_le_marginal hp f g a b)

theorem conditional_entropy_nonneg [Fintype β] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → β) (a : α) : 0 ≤ finiteEntropy (conditional p f g a) :=
  Finset.sum_nonneg (fun b _ => Real.negMulLog_nonneg
    (conditional_nonneg hp f g a b) (conditional_le_one hp f g a b))

theorem entropy_joint_ge [Fintype α] [Fintype β] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → β) :
    finiteEntropy (marginal p f) ≤ finiteEntropy (marginal p (fun ω => (f ω, g ω))) := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (f := fun a => marginal p f a * finiteEntropy (conditional p f g a))
    (fun a _ => mul_nonneg (marginal_nonneg hp f a) (conditional_entropy_nonneg hp f g a))
  rw [conditional_entropy_identity hp] at h
  linarith

/-- A pointwise mass bound gives the retained-event entropy lower bound. -/
theorem entropy_ge_neg_log_bound (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hs : ∑ ω, p ω = 1) {c : ℝ} (_hc : 0 < c) (hcap : ∀ ω, p ω ≤ c) :
    -Real.log c ≤ finiteEntropy p := by
  calc
    _ = ∑ ω, p ω * (-Real.log c) := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hz : p ω = 0
      · simp [hz]
      · have hpos : 0 < p ω := lt_of_le_of_ne (hp ω) (Ne.symm hz)
        have hl := Real.log_le_log hpos (hcap ω)
        rw [Real.negMulLog]
        nlinarith [mul_le_mul_of_nonneg_left hl (hp ω)]

end
end FiniteConditioning
end PaperMath
