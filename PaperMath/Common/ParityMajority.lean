module

public import PaperMath.Common.OddMajority
public import PaperMath.Common.WordObservationLaw

/-! Local parity simulation in F.6. For an odd number of repetitions,
complementing the underlying bit complements the vote. Thus the XOR
error is a function of the independent flips alone. -/
@[expose] public section
namespace PaperMath.LocalParity
noncomputable section
open BSC BoundedBlock
open scoped Classical
variable {ι : Type*} [Fintype ι] {n s : ℕ}

theorem no_tie (h : Odd n) (w : Fin n → Bool) :
    (n:ℝ)/2 ≠ ∑ i, boolValue (w i) := by
  intro he
  have hu (i) : boolValue (w i) = ((if w i then 1 else 0 : ℕ):ℝ) := by
    cases w i <;> simp [boolValue]
  simp_rw [hu] at he
  rw [← Nat.cast_sum] at he
  have hd : n = 2 * ∑ i, (if w i then 1 else 0 : ℕ) := by
    exact_mod_cast (show (n:ℝ) = 2 * ((∑ i, (if w i then 1 else 0 : ℕ) : ℕ):ℝ) by linarith)
  obtain ⟨a,ha⟩ := h
  omega

theorem zero_truth (w : Fin n → Bool) : noisyResponses false w = w := by
  funext i; simp [noisyResponses]

theorem equivariant (h : Odd n) (b : Bool) (w : Fin n → Bool) :
    majorityBit (noisyResponses b w) = Bool.xor b (majorityBit w) := by
  cases b
  · simp [zero_truth]
  · have hv (b : Bool) : boolValue (!b) = 1 - boolValue b := by cases b <;> simp [boolValue]
    have he : (∑ i, boolValue (!(w i))) = n - ∑ i, boolValue (w i) := by
      simp [hv,Finset.sum_sub_distrib]
    have hh := no_tie h w
    by_cases ht : (n:ℝ)/2 < ∑ i, boolValue (w i)
    · have hf : ¬ (n:ℝ)/2 < n - ∑ i, boolValue (w i) := by linarith
      simp [noisyResponses,majorityBit,he,ht,hf]
    · have hf : (n:ℝ)/2 < n - ∑ i, boolValue (w i) := by
        linarith only [lt_of_le_of_ne (not_lt.mp ht) (Ne.symm hh)]
      simp [noisyResponses,majorityBit,he,ht,hf]

def bit (b : Bool) : ZMod 2 := if b then 1 else 0
def parity (x : ι → Bool) : ZMod 2 := ∑ i, bit (x i)
def vote (w : ι → Fin n → Bool) := parity (majorityWord w)

theorem bit_xor (b c : Bool) : bit (Bool.xor b c) = bit b + bit c := by decide +revert

theorem xor (h : Odd n) (x : ι → Bool) (w : ι → Fin n → Bool) :
    vote (observationArrayEquiv x n w) = parity x + vote w := by
  change (∑ i, bit (majorityBit (noisyResponses (x i) (w i)))) = _
  simp only [equivariant h,bit_xor,Finset.sum_add_distrib]
  rfl

def trials (s : ℕ) := repetitions (32 * (s:ℝ))
def flips (p : ι → ℝ) (n : ℕ) := FiniteCoordinateLaw.weight (coordinateTapeLaw p n)

theorem flips_sum (p : ι → ℝ) (n : ℕ) : ∑ w, flips p n w = 1 :=
  FiniteCoordinateLaw.weight_sum (coordinateTapeLaw_sum p n)

theorem flips_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (w : ι → Fin n → Bool) : 0 ≤ flips p n w :=
  FiniteCoordinateLaw.weight_nonneg (coordinateTapeLaw_nonneg p hp hu n) w

def error (s : ℕ) (p : ι → ℝ) :=
  ∑ w, flips p (trials s) w * if vote w = 0 then 0 else 1

theorem small_error (hs : 1 ≤ s) (hi : Fintype.card ι ≤ s)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 3/8) :
    0 ≤ error s p ∧ error s p ≤ 1/32 := by
  have hn (w) := flips_nonneg hp (fun i => by linarith [hu i]) (n := trials s) w
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h0 : 0 < (s:ℝ) := by linarith
  have hn' := BSC.finite_word_majority_error p hp hu (trials s)
    (repetitions_pos _) (fun _ => false)
  constructor
  · exact Finset.sum_nonneg fun w _ => mul_nonneg (hn w) (by split <;> norm_num)
  apply le_trans _ (hn'.trans _)
  · apply Finset.sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left _ (hn w)
    by_cases hw : majorityWord w = fun _ => false
    · have he : vote w = 0 := by simp [vote,hw,parity,bit]
      simp [he,zero_truth,hw]
    · simp [zero_truth,hw]
      split <;> norm_num
  · have he : Real.exp (-(trials s:ℝ) / 32) ≤ 1 / (32 * (s:ℝ)) :=
      repetitions_error (by linarith)
    apply (mul_le_mul (show (Fintype.card ι:ℝ) ≤ s by exact_mod_cast hi) he
      (Real.exp_pos _).le h0.le).trans
    exact le_of_eq (by field_simp)

end
end PaperMath.LocalParity
