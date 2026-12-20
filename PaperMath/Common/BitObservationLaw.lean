module

public import PaperMath.Common.MajorityProposal

/-! The actual law on observed response values of a repeated BSC query.
The majority rule has no truth argument; truth appears only in this law. -/
@[expose] public section
namespace PaperMath
namespace BSC
noncomputable section
open scoped Classical
open FiniteProductLaw

def responseTapeEquiv (truth : Bool) (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := noisyResponses truth
  invFun := noisyResponses truth
  left_inv w := by funext i; cases truth <;> cases hw : w i <;> simp [noisyResponses, hw]
  right_inv w := by funext i; cases truth <;> cases hw : w i <;> simp [noisyResponses, hw]

def bitObservationLaw (p : ℝ) (truth : Bool) (n : ℕ) (responses : Fin n → Bool) : ℝ :=
  weight (matchingWeight p) ((responseTapeEquiv truth n).symm responses)

theorem bitObservationLaw_expect (p : ℝ) (truth : Bool) (n : ℕ)
    (f : (Fin n → Bool) → ℝ) :
    (∑ responses, bitObservationLaw p truth n responses * f responses) =
      expect (matchingWeight p) (fun flips => f (noisyResponses truth flips)) := by
  apply Fintype.sum_equiv (responseTapeEquiv truth n).symm
  intro responses
  change _ = weight (matchingWeight p) ((responseTapeEquiv truth n).symm responses) *
    f ((responseTapeEquiv truth n) ((responseTapeEquiv truth n).symm responses))
  rw [Equiv.apply_symm_apply]
  rfl

theorem bitObservationLaw_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (truth : Bool) (n : ℕ) (responses : Fin n → Bool) :
    0 ≤ bitObservationLaw p truth n responses :=
  weight_nonneg (response_weights hp hp').1 _

theorem bitObservationLaw_sum {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (truth : Bool) (n : ℕ) : ∑ responses, bitObservationLaw p truth n responses = 1 := by
  have h := bitObservationLaw_expect p truth n (fun _ => 1)
  simpa only [mul_one, expect_const (response_weights hp hp').2.1] using h

theorem bitObservationLaw_majority_error {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3 / 8)
    (truth : Bool) (n : ℕ) (hn : 0 < n) :
    (∑ responses, bitObservationLaw p truth n responses *
      if majorityBit responses ≠ truth then 1 else 0) ≤ Real.exp (-(n : ℝ) / 32) := by
  rw [bitObservationLaw_expect]
  exact finite_majority_error p hp hp' n hn truth

end
end BSC
end PaperMath
