module

public import PaperMath.Common.BSCFiniteTail

@[expose] public section
namespace PaperMath
namespace BSC
noncomputable section
open MeasureTheory ProbabilityTheory FiniteProductLaw
open scoped Classical NNReal

/-- The real indicator of an incorrect BSC response. -/
def boolValue (b : Bool) : ℝ := if b then 1 else 0

/-- Majority is a function of observed responses only; ties return false. The
source uses an odd sample count, so its actual calls never encounter a tie. -/
def majorityBit {n : ℕ} (responses : Fin n → Bool) : Bool :=
  decide ((n : ℝ) / 2 < ∑ i, boolValue (responses i))

/-- The actual observations generated from a truth bit and independent flips. -/
def noisyResponses {n : ℕ} (truth : Bool) (flips : Fin n → Bool) : Fin n → Bool :=
  fun i => Bool.xor truth (flips i)

theorem majority_wrong_implies {n : ℕ} (truth : Bool) (flips : Fin n → Bool)
    (hwrong : majorityBit (noisyResponses truth flips) ≠ truth) :
    (n : ℝ) / 2 ≤ ∑ i, boolValue (flips i) := by
  cases truth with
  | false =>
      have h : (n : ℝ) / 2 < ∑ i, boolValue (flips i) := by
        simpa [majorityBit, noisyResponses] using hwrong
      exact h.le
  | true =>
      have h : ¬ (n : ℝ) / 2 < ∑ i, boolValue (!(flips i)) := by
        simpa [majorityBit, noisyResponses] using hwrong
      have hvalue (b : Bool) : boolValue (!b) = 1 - boolValue b := by
        cases b <;> norm_num [boolValue]
      simp only [hvalue, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      linarith

/-- Hoeffding on the actual finite BSC product law, for the error-count event. -/
theorem finite_majority_count_tail (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 3 / 8)
    (n : ℕ) (hn : 0 < n) :
    expect (matchingWeight p) (fun w : Fin n → Bool =>
      if (n : ℝ) / 2 ≤ ∑ i, boolValue (w i) then 1 else 0) ≤ Real.exp (-(n : ℝ) / 32) := by
  have hw := response_weights hp (by linarith : p ≤ 1)
  let μ := pathMeasure (matchingWeight p) hw.1 hw.2.1 n
  let X : Fin n → (Fin n → Bool) → ℝ := fun i w => boolValue (w i)
  let Y : Fin n → (Fin n → Bool) → ℝ := fun i w => X i w - p
  have hX : ∀ i, AEMeasurable (X i) μ := fun i => (measurable_of_finite (X i)).aemeasurable
  have hb : ∀ i, ∀ᵐ w ∂μ, X i w ∈ Set.Icc 0 1 := by
    intro i
    exact Filter.Eventually.of_forall (fun w => by cases hwi : w i <;> norm_num [X, boolValue, hwi])
  have hm : ∀ i, (∫ w, X i w ∂μ) = p := by
    intro i
    change (∫ w, boolValue (w i) ∂pathMeasure (matchingWeight p) hw.1 hw.2.1 n) = p
    rw [integral_coordinate]
    simp [matchingWeight, boolValue]
  have hi : iIndepFun Y μ :=
    (path_independent (matchingWeight p) hw.1 hw.2.1 n (fun _ => boolValue)).comp
      (fun _ x => x - p) (fun _ => by fun_prop)
  have hY : ∀ i, HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0) μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (hX i) (hb i)
    have h' : HasSubgaussianMGF (fun w => X i w - ∫ v, X i v ∂μ) (1 / 4 : ℝ≥0) μ := by
      convert h using 1; norm_num
    simpa only [hm] using h'
  have ht := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ => (1 / 4 : ℝ≥0)) (fun i _ => hY i)
    (show (0 : ℝ) ≤ (n : ℝ) / 8 by positivity)
  have hsub : {w : Fin n → Bool | (n : ℝ) / 2 ≤ ∑ i, boolValue (w i)} ⊆
      {w | (n : ℝ) / 8 ≤ ∑ i, Y i w} := by
    intro w hw
    change (n : ℝ) / 8 ≤ ∑ i, (boolValue (w i) - p)
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (n : ℝ) / 2 ≤ ∑ i, boolValue (w i) at hw
    nlinarith [mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg n)]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hden : ((∑ _ : Fin n, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = (n : ℝ) / 4 := by
    simp [div_eq_mul_inv]
  have he : -((n : ℝ) / 8) ^ 2 / (2 * ((n : ℝ) / 4)) = -(n : ℝ) / 32 := by
    field_simp
    ring
  have h := (measureReal_mono hsub).trans ht
  rw [hden, he] at h
  change (pathMeasure (matchingWeight p) hw.1 hw.2.1 n).real
    {w | (n : ℝ) / 2 ≤ ∑ i, boolValue (w i)} ≤ _ at h
  rw [pathMeasure_event] at h
  exact h

/-- The implemented finite-sample majority rule has the stated error bound at
either truth bit, with no assumed concentration or correctness premise. -/
theorem finite_majority_error (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 3 / 8)
    (n : ℕ) (hn : 0 < n) (truth : Bool) :
    expect (matchingWeight p) (fun w : Fin n → Bool =>
      if majorityBit (noisyResponses truth w) ≠ truth then 1 else 0) ≤
      Real.exp (-(n : ℝ) / 32) := by
  apply (expect_mono (response_weights hp (by linarith : p ≤ 1)).1 ?_).trans
    (finite_majority_count_tail p hp hp' n hn)
  intro w
  split_ifs with hwrong hcount
  · rfl
  · exact False.elim (hcount (majority_wrong_implies truth w hwrong))
  · norm_num
  · rfl

end
end BSC
end PaperMath
