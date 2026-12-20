module

public import PaperMath.Common.GraphDecoder
public import PaperMath.Common.GraphIndependence

/-! The exact rational criterion at the end of L.5. Group the error law by additive word. This expression uses no true word, observed syndrome or particular noise realization. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {b s : ℕ}

def failure (H : Mat b r) (p : Fin r → ℝ) (s : ℕ) :=
  prob (flips p s) (fun w => nearest H (H.mulVec (errorWord w)) ≠ errorWord w)

def failureQ (H : Mat b r) (a : Fin r → ℚ) (s : ℕ) : ℚ :=
  ∑ e : Bits r, (∏ i, if e i = 0 then 1-rateQ (a i) s else rateQ (a i) s) *
    if nearest H (H.mulVec e) ≠ e then 1 else 0

theorem group_errors (p : Fin r → ℝ) (s : ℕ) (A : Bits r → Prop) :
    prob (flips p s) (fun w => A (errorWord w)) =
    ∑ e, prob (flips p s) (fun w => errorWord w = e) * flag (A e) := by
  simp only [prob,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Bits r))]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (errorWord w)]
  · simp [flag]
  · intro e _ he
    rw [flag_zero (Ne.symm he),mul_zero,zero_mul]
  · simp

theorem failure_rational (H : Mat b r) (a : Fin r → ℚ) (s : ℕ) :
    failure H (fun i => (a i:ℝ)) s = (failureQ H a s:ℝ) := by
  unfold failure failureQ
  rw [group_errors (fun i => (a i:ℝ)) s (fun e => nearest H (H.mulVec e) ≠ e),Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [error_distribution,Rat.cast_mul,Rat.cast_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [rate_rational]
    split <;> simp
  · by_cases h : nearest H (H.mulVec e) = e <;> simp [h,flag]

theorem failure_test (H : Mat b r) (a : Fin r → ℚ) (s : ℕ) :
    failure H (fun i => (a i:ℝ)) s ≤ 1/4 ↔ failureQ H a s ≤ 1/4 := by
  rw [failure_rational,show (1:ℝ)/4 = ((1/4:ℚ):ℝ) by norm_num,Rat.cast_le]

theorem success_formula (H : Mat b r) (p : Fin r → ℝ) (ho : Odd s) (x : Bits r) :
    prob (BSC.wordObservationLaw p x s)
      (fun w => adjust H (H.mulVec x) (BSC.binaryMajorityWord w) = x) =
      1 - failure H p s := by
  have he := vote_distribution p ho x (fun y => flag (adjust H (H.mulVec x) y = x))
  change _ = prob (flips p s) (fun w => adjust H (H.mulVec x) (x+errorWord w) = x) at he
  apply he.trans
  simp only [adjust_correct,failure,ne_eq,prob_not (flips_sum p s),sub_sub_cancel]

end
end PaperMath.Graph
