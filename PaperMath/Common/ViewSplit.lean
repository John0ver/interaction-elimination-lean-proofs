module

public import PaperMath.Common.ViewRefinement

/-! B.44–B.45. Split by the whole-success indicator. The extra binary
value costs at most one bit, including when one event has zero mass. -/
@[expose] public section
namespace PaperMath.TranscriptEntropy
noncomputable section
open FiniteConditioning
open scoped Classical
variable {Ω α β κ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype κ]
  {p q : Ω → ℝ}

def cut (p : Ω → ℝ) (E : Ω → Bool) (b : Bool) (x : Ω) := if E x = b then p x else 0

omit [Fintype Ω] in
theorem cut_nonneg (hp : ∀ x, 0 ≤ p x) (E : Ω → Bool) (b : Bool) (x : Ω) :
    0 ≤ cut p E b x := by unfold cut; split_ifs <;> simp [hp]

theorem split_entropy (p : Ω → ℝ) (E : Ω → Bool) :
    finiteEntropy (cut p E true) + finiteEntropy (cut p E false) = finiteEntropy p := by
  rw [finiteEntropy,finiteEntropy,finiteEntropy,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : E x <;> simp [cut,hx]

theorem split_marginal (p : Ω → ℝ) (f : Ω → α) (E : Ω → Bool) :
    finiteEntropy (marginal (cut p E true) f) + finiteEntropy (marginal (cut p E false) f) =
      finiteEntropy (marginal p (fun x => (f x,E x))) := by
  have he (a b) : marginal p (fun x => (f x,E x)) (a,b) = marginal (cut p E b) f a := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : f x = a <;> simp [cut,hx]
  simp only [finiteEntropy,Fintype.sum_prod_type,Fintype.sum_bool,he,Finset.sum_add_distrib]

theorem weighted_cap (hp : ∀ x, 0 ≤ p x) (f : Ω → α) (r : Ω → β) :
    weighted p f r ≤ (∑ x, p x) * Real.log (Fintype.card β) := by
  rw [← marginal_sum p f,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : marginal p f a = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left
    (finiteEntropy_le_log_card _ (conditional_nonneg hp f r a) (conditional_sum p f r a h))
    (marginal_nonneg hp f a)

theorem loss_cap (hp : ∀ x, 0 ≤ p x) (f : Ω → α) :
    finiteEntropy p - finiteEntropy (marginal p f) ≤ (∑ x, p x) * Real.log (Fintype.card Ω) := by
  have h := weighted_cap hp f id
  have hid : marginal p id = p := by funext x; simp [marginal]
  have h' := entropy_eq_of_fibers p (fun x => (f x,id x)) id
    (fun x y => ⟨fun h => (Prod.mk.inj h).2, fun h => by change x = y at h; rw [h]⟩)
  rw [weighted,conditional_entropy_identity hp,h',hid] at h
  exact h

theorem appendix_B44 (p : Ω → ℝ) (f : Ω → α) (E : Ω → Bool) :
    finiteEntropy (cut p E true) - finiteEntropy (marginal (cut p E true) f) =
      finiteEntropy p - finiteEntropy (marginal p (fun x => (f x,E x))) -
        (finiteEntropy (cut p E false) - finiteEntropy (marginal (cut p E false) f)) := by
  linarith only [split_entropy p E,split_marginal p f E]

theorem appendix_B45 (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (f : Ω → α) (E : Ω → Bool) :
    finiteEntropy p - finiteEntropy (marginal p f) - Real.log 2 -
      (∑ x, cut p E false x) * Real.log (Fintype.card Ω) ≤
    finiteEntropy (cut p E true) - finiteEntropy (marginal (cut p E true) f) := by
  have h := weighted_cap hp f E
  rw [weighted,conditional_entropy_identity hp,hs,Fintype.card_bool,Nat.cast_ofNat] at h
  rw [appendix_B44]
  linarith only [h,loss_cap (cut_nonneg hp E false) f]

end
end PaperMath.TranscriptEntropy
