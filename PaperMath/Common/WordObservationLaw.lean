module

public import PaperMath.Common.WordMajority
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace PaperMath
namespace BSC
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- A fixed public identification of the two binary alphabets. -/
def boolBitEquiv : Bool ≃ ZMod 2 := Fintype.equivOfCardEq (by simp [ZMod.card])

def boolWordEquiv : (ι → Bool) ≃ (ι → ZMod 2) where
  toFun b i := boolBitEquiv (b i)
  invFun x i := boolBitEquiv.symm (x i)
  left_inv b := by funext i; exact boolBitEquiv.symm_apply_apply (b i)
  right_inv x := by funext i; exact boolBitEquiv.apply_symm_apply (x i)

/-- Converting between independent flips and the observations uses a finite bijection. -/
def observationArrayEquiv (truth : ι → Bool) (n : ℕ) :
    (ι → Fin n → Bool) ≃ (ι → Fin n → Bool) where
  toFun w i := noisyResponses (truth i) (w i)
  invFun w i := noisyResponses (truth i) (w i)
  left_inv w := by
    funext i j
    cases hi : truth i <;> cases hw : w i j <;> simp [noisyResponses, hi, hw]
  right_inv w := by
    funext i j
    cases hi : truth i <;> cases hw : w i j <;> simp [noisyResponses, hi, hw]

/-- The truth influences the law of the observed responses, never the proposal rule. -/
def wordObservationLaw (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ)
    (responses : ι → Fin n → Bool) : ℝ :=
  FiniteCoordinateLaw.weight (coordinateTapeLaw p n)
    ((observationArrayEquiv (boolWordEquiv.symm x) n).symm responses)

/-- Actual observation-only block proposal. -/
def binaryMajorityWord {n : ℕ} (responses : ι → Fin n → Bool) : ι → ZMod 2 :=
  boolWordEquiv (majorityWord responses)

theorem wordObservationLaw_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 1) (x : ι → ZMod 2) (n : ℕ) (responses : ι → Fin n → Bool) :
    0 ≤ wordObservationLaw p x n responses :=
  FiniteCoordinateLaw.weight_nonneg (coordinateTapeLaw_nonneg p hp hp' n) _

/-- Finite change of variables from observation tapes back to independent flips. -/
theorem wordObservationLaw_expect (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ)
    (f : (ι → Fin n → Bool) → ℝ) :
    (∑ responses, wordObservationLaw p x n responses * f responses) =
      FiniteCoordinateLaw.expect (coordinateTapeLaw p n)
        (fun w => f ((observationArrayEquiv (boolWordEquiv.symm x) n) w)) := by
  apply Fintype.sum_equiv (observationArrayEquiv (boolWordEquiv.symm x) n).symm
  intro responses
  change _ = FiniteCoordinateLaw.weight (coordinateTapeLaw p n)
    ((observationArrayEquiv (boolWordEquiv.symm x) n).symm responses) *
      f ((observationArrayEquiv (boolWordEquiv.symm x) n)
        ((observationArrayEquiv (boolWordEquiv.symm x) n).symm responses))
  rw [Equiv.apply_symm_apply]
  rfl

theorem wordObservationLaw_sum (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ) :
    ∑ responses, wordObservationLaw p x n responses = 1 := by
  have h := wordObservationLaw_expect p x n (fun _ => 1)
  simpa only [mul_one, FiniteCoordinateLaw.expect_const (coordinateTapeLaw_sum p n)] using h

/-- The whole-block error estimate for the same proposal rule at every possible truth. -/
theorem wordObservationLaw_error (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 3 / 8) (n : ℕ) (hn : 0 < n) (x : ι → ZMod 2) :
    (∑ responses, wordObservationLaw p x n responses *
      if binaryMajorityWord responses ≠ x then 1 else 0) ≤
      (Fintype.card ι : ℝ) * Real.exp (-(n : ℝ) / 32) := by
  rw [wordObservationLaw_expect]
  have h := finite_word_majority_error p hp hp' n hn (boolWordEquiv.symm x)
  convert h using 1
  apply congrArg (FiniteCoordinateLaw.expect (coordinateTapeLaw p n))
  funext w
  have he : binaryMajorityWord ((observationArrayEquiv (boolWordEquiv.symm x) n) w) ≠ x ↔
      majorityWord (fun i => noisyResponses (boolWordEquiv.symm x i) (w i)) ≠ boolWordEquiv.symm x := by
    change boolWordEquiv (majorityWord (fun i => noisyResponses (boolWordEquiv.symm x i) (w i))) ≠ x ↔ _
    constructor
    · intro hne heq
      apply hne
      simpa only [Equiv.apply_symm_apply] using congrArg boolWordEquiv heq
    · intro hne heq
      apply hne
      simpa only [Equiv.symm_apply_apply] using congrArg boolWordEquiv.symm heq
  by_cases hh : binaryMajorityWord ((observationArrayEquiv (boolWordEquiv.symm x) n) w) ≠ x
  · simp only [ite_eq_left hh, ite_eq_left (he.mp hh)]
  · simp only [ite_eq_right hh, ite_eq_right (fun h => hh (he.mpr h))]

theorem wordObservationLaw_proposal_error (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 3 / 8) (hr : 1 ≤ Fintype.card ι) (x : ι → ZMod 2) :
    let n := C2.majoritySamples ((Fintype.card ι : ℝ) + 1)
    (∑ responses, wordObservationLaw p x n responses *
      if binaryMajorityWord responses ≠ x then 1 else 0) ≤ (1 : ℝ) / 10 := by
  have hr1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  apply (wordObservationLaw_error p hp hp' _ (C2.majoritySamples_pos _) x).trans
  have he := C2.majoritySamples_proposal_error (a := (Fintype.card ι : ℝ) + 1) (by linarith)
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Fintype.card ι))).trans
  rw [mul_one_div]
  apply (div_le_iff₀ (by positivity : 0 < 16 * ((Fintype.card ι : ℝ) + 1))).mpr
  nlinarith

theorem wordObservationLaw_fallback_error (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 3 / 8) (hr : 1 ≤ Fintype.card ι)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma ≤ 1) (x : ι → ZMod 2) :
    let n := C2.majoritySamples (4 * (Fintype.card ι : ℝ) / sigma)
    (∑ responses, wordObservationLaw p x n responses *
      if binaryMajorityWord responses ≠ x then 1 else 0) ≤ sigma / 4 := by
  have hr1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < Fintype.card ι := by linarith
  have ha : 1 ≤ 4 * (Fintype.card ι : ℝ) / sigma := (le_div_iff₀ hsigma).mpr (by linarith)
  apply (wordObservationLaw_error p hp hp' _ (C2.majoritySamples_pos _) x).trans
  calc
    _ ≤ (Fintype.card ι : ℝ) * (1 / (4 * (Fintype.card ι : ℝ) / sigma)) :=
      mul_le_mul_of_nonneg_left (C2.majoritySamples_error ha) hr0.le
    _ = _ := by field_simp

end
end BSC
end PaperMath
