module

public import PaperMath.Common.MajorityProposal
public import PaperMath.Common.FiniteCoordinateLaw
public import PaperMath.Common.C2Numerics

@[expose] public section
namespace PaperMath
namespace BSC
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- Independent finite BSC tapes for all coordinates, with their own noise probabilities. -/
def coordinateTapeLaw (p : ι → ℝ) (n : ℕ) (i : ι) (w : Fin n → Bool) : ℝ :=
  FiniteProductLaw.weight (matchingWeight (p i)) w

omit [Fintype ι] in
theorem coordinateTapeLaw_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 1) (n : ℕ) (i : ι) (w : Fin n → Bool) :
    0 ≤ coordinateTapeLaw p n i w :=
  FiniteProductLaw.weight_nonneg (response_weights (hp i) (hp' i)).1 w

omit [Fintype ι] in
theorem coordinateTapeLaw_sum (p : ι → ℝ) (n : ℕ) (i : ι) :
    ∑ w, coordinateTapeLaw p n i w = 1 := by
  apply FiniteProductLaw.weight_sum
  simp [matchingWeight]

/-- The block proposal uses only its observed response array. -/
def majorityWord {n : ℕ} (responses : ι → Fin n → Bool) : ι → Bool :=
  fun i => majorityBit (responses i)

theorem finite_word_majority_error (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 3 / 8) (n : ℕ) (hn : 0 < n) (truth : ι → Bool) :
    FiniteCoordinateLaw.expect (coordinateTapeLaw p n) (fun w =>
      if majorityWord (fun i => noisyResponses (truth i) (w i)) ≠ truth then 1 else 0) ≤
      (Fintype.card ι : ℝ) * Real.exp (-(n : ℝ) / 32) := by
  classical
  let E : ι → (ι → Fin n → Bool) → Prop :=
    fun i w => majorityBit (noisyResponses (truth i) (w i)) ≠ truth i
  have heq (w : ι → Fin n → Bool) :
      majorityWord (fun i => noisyResponses (truth i) (w i)) ≠ truth ↔ ∃ i, E i w := by
    change (fun i => majorityBit (noisyResponses (truth i) (w i))) ≠ truth ↔ _
    simp only [Ne, funext_iff, not_forall, E]
  have hU := FiniteCoordinateLaw.union_bound (coordinateTapeLaw p n)
    (coordinateTapeLaw_nonneg p hp (fun i => by linarith [hp' i]) n) E
  have hsum : (∑ i, FiniteCoordinateLaw.expect (coordinateTapeLaw p n)
      (fun w => if E i w then 1 else 0)) ≤ (Fintype.card ι : ℝ) * Real.exp (-(n : ℝ) / 32) := by
    calc
      _ ≤ ∑ _i : ι, Real.exp (-(n : ℝ) / 32) := by
        apply Finset.sum_le_sum
        intro i _
        change FiniteCoordinateLaw.expect (coordinateTapeLaw p n)
          (fun w => if majorityBit (noisyResponses (truth i) (w i)) ≠ truth i then 1 else 0) ≤ _
        rw [FiniteCoordinateLaw.expect_coordinate _ (coordinateTapeLaw_sum p n) i
          (fun w : Fin n → Bool => if majorityBit (noisyResponses (truth i) w) ≠ truth i then 1 else 0)]
        exact finite_majority_error (p i) (hp i) (hp' i) n hn (truth i)
      _ = _ := by simp
  have hresult := hU.trans (by
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (FiniteCoordinateLaw.expect (coordinateTapeLaw p n))
    funext w
    split_ifs <;> rfl)
  convert hresult using 1
  apply congrArg (FiniteCoordinateLaw.expect (coordinateTapeLaw p n))
  funext w
  by_cases h : majorityWord (fun i => noisyResponses (truth i) (w i)) ≠ truth
  · have hE := (heq w).mp h
    simp only [ite_eq_left h, ite_eq_left hE]
  · have hE : ¬ ∃ i, E i w := fun he => h ((heq w).mpr he)
    simp only [ite_eq_right h, ite_eq_right hE]

/-- The proposal sample count in C.2 yields error at most 1/10 for the whole block. -/
theorem proposal_error_le_tenth (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 3 / 8) (hr : 1 ≤ Fintype.card ι) (truth : ι → Bool) :
    let n := C2.majoritySamples ((Fintype.card ι : ℝ) + 1)
    FiniteCoordinateLaw.expect (coordinateTapeLaw p n) (fun w =>
      if majorityWord (fun i => noisyResponses (truth i) (w i)) ≠ truth then 1 else 0) ≤ (1 : ℝ) / 10 := by
  have hr1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  apply (finite_word_majority_error p hp hp' _ (C2.majoritySamples_pos _) truth).trans
  have he := C2.majoritySamples_proposal_error (a := (Fintype.card ι : ℝ) + 1) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Fintype.card ι))
  apply hmul.trans
  have hd : 0 < 16 * ((Fintype.card ι : ℝ) + 1) := by positivity
  rw [mul_one_div]
  apply (div_le_iff₀ hd).mpr
  nlinarith

/-- The fallback in (C.15) has whole-block error at most sigma/4. -/
theorem fallback_error_le_quarter (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 3 / 8) (hr : 1 ≤ Fintype.card ι)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma ≤ 1) (truth : ι → Bool) :
    let n := C2.majoritySamples (4 * (Fintype.card ι : ℝ) / sigma)
    FiniteCoordinateLaw.expect (coordinateTapeLaw p n) (fun w =>
      if majorityWord (fun i => noisyResponses (truth i) (w i)) ≠ truth then 1 else 0) ≤ sigma / 4 := by
  have hr1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < Fintype.card ι := by linarith
  have ha : 1 ≤ 4 * (Fintype.card ι : ℝ) / sigma := (le_div_iff₀ hsigma).mpr (by linarith)
  apply (finite_word_majority_error p hp hp' _ (C2.majoritySamples_pos _) truth).trans
  calc
    _ ≤ (Fintype.card ι : ℝ) * (1 / (4 * (Fintype.card ι : ℝ) / sigma)) :=
      mul_le_mul_of_nonneg_left (C2.majoritySamples_error ha) hr0.le
    _ = _ := by field_simp

end
end BSC
end PaperMath
