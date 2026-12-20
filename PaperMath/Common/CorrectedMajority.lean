module

public import PaperMath.Common.CorrectionCell

/-! The expected Hamming distance and the Markov bound for the
corrected proposal. The majority word is formed from the observed
bits. Only its probability law has the true word as argument. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open BSC
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {p : ι → ℝ} {n t : ℕ} {H : Matrix ρ ι (ZMod 2)}

theorem bit_error (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (hn : 0 < n)
    (x : Word ι) (i : ι) :
    (∑ w, wordObservationLaw p x n w *
      if x i ≠ binaryMajorityWord w i then 1 else 0) ≤ Real.exp (-(n:ℝ)/32) := by
  rw [wordObservationLaw_expect]
  let b := boolWordEquiv.symm x i
  let f := fun w : Fin n → Bool => if majorityBit (noisyResponses b w) ≠ b then (1:ℝ) else 0
  have hh : FiniteCoordinateLaw.expect (coordinateTapeLaw p n) (fun w => f (w i)) ≤
      Real.exp (-(n:ℝ)/32) := by
    rw [FiniteCoordinateLaw.expect_coordinate _ (coordinateTapeLaw_sum p n) i f]
    exact finite_majority_error (p i) (by linarith [(hp i).1]) (hp i).2 n hn b
  convert hh using 1
  apply congrArg (FiniteCoordinateLaw.expect (coordinateTapeLaw p n))
  funext w
  change (if x i ≠ boolBitEquiv (majorityBit (noisyResponses b (w i))) then _ else _) = _
  have hx : x i = boolBitEquiv b := (boolBitEquiv.apply_symm_apply (x i)).symm
  rw [hx]
  simp only [f,ne_eq,Equiv.apply_eq_iff_eq]
  simp [eq_comm]

theorem mean_distance (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (hn : 0 < n) (x : Word ι) :
    (∑ w, wordObservationLaw p x n w *
      ((differingCoordinates x (binaryMajorityWord w)).card:ℝ)) ≤
      Fintype.card ι * Real.exp (-(n:ℝ)/32) := by
  have h (y : Word ι) :
      ((differingCoordinates x y).card:ℝ) = ∑ i, if x i ≠ y i then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => bit_error hp hn x i

theorem proposal_mass (hs : Separated H t) (s : Word ρ)
    (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (hn : 0 < n) (ht : 0 < t)
    (he : Fintype.card ι * Real.exp (-(n:ℝ)/32) ≤ (t:ℝ)/4)
    {x : Word ι} (hx : x ∈ cell H s) :
    3/4 ≤ ∑ w, wordObservationLaw p x n w *
      if propose H t s (binaryMajorityWord w) = x then 1 else 0 := by
  have hh (w : ι → Fin n → Bool) :
      wordObservationLaw p x n w * (t:ℝ) ≤
      wordObservationLaw p x n w * ((differingCoordinates x (binaryMajorityWord w)).card:ℝ) +
      t * (wordObservationLaw p x n w *
        if propose H t s (binaryMajorityWord w) = x then (1:ℝ) else 0) := by
    have h0 := wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
      (fun i => by linarith [(hp i).2]) x n w
    split
    · rw [mul_one,mul_comm (t:ℝ)]
      exact le_add_of_nonneg_left (by positivity)
    · rename_i ha
      have h1 := lt_of_not_ge (fun h => ha (proposal_correct hs s x _ hx h))
      rw [mul_zero,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h1.le) h0
  have h := Finset.sum_le_sum (s := Finset.univ) fun w _ => hh w
  rw [← Finset.sum_mul,wordObservationLaw_sum,one_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ht : 0 < (t:ℝ))
  linarith only [h,(mean_distance hp hn x).trans he]

end
end PaperMath.Correction
