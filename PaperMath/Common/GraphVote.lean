module

public import PaperMath.Common.GraphProbability
public import PaperMath.Common.ParityMajority

/-! L.27. The binary alphabet may have either public identification. An odd sample count makes the additive majority error independent of the unknown word. Its coordinate probabilities are explicit finite sums. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open BSC
variable {s : ℕ} {p : Fin r → ℝ}

def Noise (p : Fin r → ℝ) : Prop := ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8

theorem Noise.nonneg (h : Noise p) (i : Fin r) : 0 ≤ p i := by linarith [(h i).1]
theorem Noise.le_one (h : Noise p) (i : Fin r) : p i ≤ 1 := by linarith [(h i).2]

abbrev Tape (r s : ℕ) := Fin r → Fin s → Bool
def errorWord (w : Tape r s) : Bits r := fun i => LocalParity.bit (majorityBit (w i))
def flips (p : Fin r → ℝ) (s : ℕ) := FiniteCoordinateLaw.weight (coordinateTapeLaw p s)
def errorRate (p : Fin r → ℝ) (s : ℕ) (i : Fin r) :=
  prob (coordinateTapeLaw p s i) (fun w => majorityBit w = true)

theorem flips_sum (p : Fin r → ℝ) (s : ℕ) : ∑ w, flips p s w = 1 :=
  by
    unfold flips FiniteCoordinateLaw.weight
    rw [← Fintype.prod_sum]
    simp [coordinateTapeLaw_sum]

theorem Noise.flips_nonneg (h : Noise p) (s : ℕ) (w : Tape r s) : 0 ≤ flips p s w :=
  FiniteCoordinateLaw.weight_nonneg (coordinateTapeLaw_nonneg p h.nonneg h.le_one s) w

theorem bit_flip (b c : Bool) :
    boolBitEquiv (Bool.xor b c) = boolBitEquiv b + LocalParity.bit c := by
  cases c
  · simp [LocalParity.bit]
  · have hn : boolBitEquiv (Bool.xor b true) ≠ boolBitEquiv b := by
      apply boolBitEquiv.injective.ne
      cases b <;> decide
    rcases ResidualChecks.binaryScalar_cases (boolBitEquiv b) with ha|ha <;>
      rcases ResidualChecks.binaryScalar_cases (boolBitEquiv (Bool.xor b true)) with hb|hb <;>
      rw [hb,ha] at hn ⊢ <;> first | contradiction | simp [LocalParity.bit,CharTwo.add_self_eq_zero]

theorem vote_xor (ho : Odd s) (x : Bits r) (w : Tape r s) :
    binaryMajorityWord (observationArrayEquiv (boolWordEquiv.symm x) s w) =
      x + errorWord w := by
  funext i
  change boolBitEquiv (majorityBit (noisyResponses (boolBitEquiv.symm (x i)) (w i))) = _
  rw [LocalParity.equivariant ho,bit_flip,Equiv.apply_symm_apply]
  rfl

theorem vote_distribution (p : Fin r → ℝ) (ho : Odd s) (x : Bits r) (f : Bits r → ℝ) :
    (∑ y, wordObservationLaw p x s y * f (binaryMajorityWord y)) =
      ∑ w, flips p s w * f (x + errorWord w) := by
  apply Fintype.sum_equiv (observationArrayEquiv (boolWordEquiv.symm x) s).symm
  intro y
  have h := vote_xor ho x ((observationArrayEquiv (boolWordEquiv.symm x) s).symm y)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  rfl

theorem Noise.rate_nonneg (h : Noise p) (s : ℕ) (i : Fin r) : 0 ≤ errorRate p s i :=
  prob_nonneg (coordinateTapeLaw_nonneg p h.nonneg h.le_one s i) _

theorem Noise.rate_le (h : Noise p) (hs : 0 < s) (i : Fin r) :
    errorRate p s i ≤ Real.exp (-(s:ℝ)/32) := by
  have hb := finite_majority_error (p i) (h.nonneg i) (h i).2 s hs false
  simpa [errorRate,prob,flag,coordinateTapeLaw,FiniteProductLaw.expect,LocalParity.zero_truth] using hb

def rateQ (a : ℚ) (s : ℕ) : ℚ :=
  ∑ w : Fin s → Bool, (∏ j, if w j then a else 1-a) * if majorityBit w then 1 else 0

theorem rate_rational (a : Fin r → ℚ) (i : Fin r) (s : ℕ) :
    errorRate (fun j => (a j:ℝ)) s i = (rateQ (a i) s:ℝ) := by
  unfold errorRate prob rateQ
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Rat.cast_mul,Rat.cast_prod]
  simp [flag,coordinateTapeLaw,FiniteProductLaw.weight,matchingWeight,apply_ite Rat.cast]

theorem error_mem (w : Tape r s) (i : Fin r) :
    i ∈ supp (errorWord w) ↔ majorityBit (w i) = true := by
  simp [errorWord,LocalParity.bit]

end
end PaperMath.Graph
