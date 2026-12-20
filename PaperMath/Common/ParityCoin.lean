module

public import PaperMath.Common.ParityMajority

/-! The extra independent flip is a rational probability. The effective
probability, including vote errors, is exactly the requested noise. -/
@[expose] public section
namespace PaperMath.LocalParity
noncomputable section
open BSC BoundedBlock
open scoped Classical
variable {ι : Type*} [Fintype ι] {s : ℕ} {q p : ℝ}

def extra (q p : ℝ) := (p-q)/(1-2*q)

theorem extra_spec (hq : 0 ≤ q ∧ q ≤ 1/32) (hp : 1/8 ≤ p ∧ p ≤ 3/8) :
    0 ≤ extra q p ∧ extra q p ≤ 1 ∧
    q*(1-extra q p) + (1-q)*extra q p = p := by
  have h : 0 < 1 - 2*q := by linarith
  unfold extra
  refine ⟨div_nonneg (by linarith) h.le,(div_le_iff₀ h).mpr (by linarith),?_⟩
  linear_combination div_mul_cancel₀ (p-q) h.ne'

def rateQ (s : ℕ) (p : ι → ℚ) : ℚ :=
  ∑ w : ι → Fin (trials s) → Bool,
    (∏ i, ∏ j, if w i j then p i else 1 - p i) * if vote w = 0 then 0 else 1

theorem rateQ_eq (s : ℕ) (p : ι → ℚ) :
    (rateQ s p:ℝ) = error s (fun i => (p i:ℝ)) := by
  unfold rateQ error flips FiniteCoordinateLaw.weight coordinateTapeLaw
    FiniteProductLaw.weight matchingWeight
  push_cast
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    split <;> simp
  · split <;> simp

theorem rational_flip (s : ℕ) (p : ι → ℚ) (d : ℚ) :
    extra (error s (fun i => (p i:ℝ))) (d:ℝ) =
      (((d-rateQ s p)/(1-2*rateQ s p):ℚ):ℝ) := by
  simp [extra,rateQ_eq]

def overhead (s : ℕ) : ℝ := 600 * (s:ℝ) * Real.log ((s:ℝ)+1)

theorem overhead_bounds (hs : 1 ≤ s) : 1 ≤ overhead s ∧
    (s:ℝ) * trials s ≤ overhead s := by
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by linarith : (2:ℝ) ≤ (s:ℝ)+1)
  have h2 := Real.log_two_gt_d9
  have he : Real.log (32 * (s:ℝ)) ≤ 6 * Real.log ((s:ℝ)+1) := by
    rw [show (32:ℝ) = 2^5 by norm_num,Real.log_mul (by norm_num) (by linarith),Real.log_pow]
    push_cast
    linarith [Real.log_le_log (by linarith : 0 < (s:ℝ))
      (by linarith : (s:ℝ) ≤ (s:ℝ)+1)]
  have ht : (trials s:ℝ) ≤ 600 * Real.log ((s:ℝ)+1) :=
    (repetitions_le (by linarith : (2:ℝ) ≤ 32 * (s:ℝ))).trans (by linarith)
  unfold overhead
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h (Real.log_nonneg (by linarith : (1:ℝ) ≤ s+1))]
  · linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg s)]

end
end PaperMath.LocalParity
