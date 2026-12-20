module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section
namespace PaperMath
namespace FiniteProductLaw
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α]

/-- The actual product weight of a finite sequence of fresh draws. -/
def weight (p : α → ℝ) {T : ℕ} (w : Fin T → α) : ℝ := ∏ i, p (w i)

/-- Expectation on the actual finite product space. -/
def expect (p : α → ℝ) {T : ℕ} (f : (Fin T → α) → ℝ) : ℝ :=
  ∑ w, weight p w * f w

omit [Fintype α] in
theorem weight_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) {T : ℕ} (w : Fin T → α) :
    0 ≤ weight p w := Finset.prod_nonneg (fun i _ => hp (w i))

theorem weight_sum {p : α → ℝ} (hs : ∑ x, p x = 1) (T : ℕ) :
    ∑ w : Fin T → α, weight p w = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [hs]

omit [Fintype α] in
@[simp] theorem weight_cons (p : α → ℝ) {T : ℕ} (x : α) (w : Fin T → α) :
    weight p (Fin.cons x w) = p x * weight p w := by
  simp only [weight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

omit [Fintype α] in
def sequenceConsEquiv (T : ℕ) : (Fin (T + 1) → α) ≃ α × (Fin T → α) where
  toFun w := (w 0, fun i => w i.succ)
  invFun xw := Fin.cons xw.1 xw.2
  left_inv w := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv xw := by cases xw; rfl

theorem expect_cons (p : α → ℝ) {T : ℕ} (f : (Fin (T + 1) → α) → ℝ) :
    expect p f = ∑ x, p x * expect p (fun w : Fin T → α => f (Fin.cons x w)) := by
  unfold expect
  calc
    _ = ∑ xw : α × (Fin T → α), weight p (Fin.cons xw.1 xw.2) * f (Fin.cons xw.1 xw.2) := by
      apply Fintype.sum_equiv (sequenceConsEquiv T)
      intro w
      have hw := (sequenceConsEquiv T).left_inv w
      change Fin.cons (w 0) (fun i => w i.succ) = w at hw
      change weight p w * f w = weight p (Fin.cons (w 0) (fun i => w i.succ)) *
        f (Fin.cons (w 0) (fun i => w i.succ))
      rw [hw]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [weight_cons, Finset.mul_sum, mul_assoc]

theorem expect_const {p : α → ℝ} (hs : ∑ x, p x = 1) (T : ℕ) (c : ℝ) :
    expect p (fun _ : Fin T → α => c) = c := by
  rw [expect, ← Finset.sum_mul, weight_sum hs, one_mul]

theorem expect_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) {T : ℕ}
    {f : (Fin T → α) → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ expect p f :=
  Finset.sum_nonneg (fun w _ => mul_nonneg (weight_nonneg hp w) (hf w))

theorem expect_mono {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) {T : ℕ}
    {f g : (Fin T → α) → ℝ} (hfg : ∀ w, f w ≤ g w) : expect p f ≤ expect p g :=
  Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hfg w) (weight_nonneg hp w))

theorem expect_add (p : α → ℝ) {T : ℕ} (f g : (Fin T → α) → ℝ) :
    expect p (fun w => f w + g w) = expect p f + expect p g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_mul_const (p : α → ℝ) {T : ℕ} (f : (Fin T → α) → ℝ) (c : ℝ) :
    expect p (fun w => f w * c) = expect p f * c := by
  simp only [expect, ← mul_assoc]
  rw [Finset.sum_mul]

theorem expect_zero_length (p : α → ℝ) (f : (Fin 0 → α) → ℝ) :
    expect p f = f Fin.elim0 := by
  simp only [expect, weight, Fin.prod_univ_zero, one_mul, Fintype.sum_unique]
  congr 1

theorem expect_succ (p : α → ℝ) {T : ℕ} (f : (Fin (T + 1) → α) → ℝ) :
    expect p f = ∑ x, p x * expect p (fun w : Fin T → α => f (Fin.cons x w)) :=
  expect_cons p f

theorem expect_const_mul (p : α → ℝ) {T : ℕ} (c : ℝ) (f : (Fin T → α) → ℝ) :
    expect p (fun w => c * f w) = c * expect p f := by
  simpa only [mul_comm] using expect_mul_const p f c

theorem expect_product (p f : α → ℝ) (T : ℕ) :
    expect p (fun w : Fin T → α => ∏ i, f (w i)) = (∑ x, p x * f x) ^ T := by
  simp only [expect, weight, ← Finset.prod_mul_distrib]
  simpa using (Fintype.prod_sum (fun _ : Fin T => fun x : α => p x * f x)).symm

end
end FiniteProductLaw
end PaperMath
