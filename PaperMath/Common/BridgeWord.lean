module

public import PaperMath.Common.BridgeArray

/-! The public alphabet used by the majority lemmas may be either bijection with the two field elements. Translate each actual response by the same bijection. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol BSC
variable {ι : Type*}

namespace Program

def bitCode : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z ≠ 0)
  left_inv := by decide
  right_inv := by decide

def convertBit := bitCode.trans boolBitEquiv.symm

def symbol (i : ι) : Program ι Bool := (read i).map convertBit

theorem symbol_fixed (i : ι) (p : ι → ℝ) (x : ι → ZMod 2) :
    (symbol i).Fixed p (observedBits x)
      (responseMass (p i) (boolBitEquiv.symm (x i))) 1 := by
  intro f
  rw [symbol,map_eval,read_eval]
  apply Fintype.sum_equiv convertBit
  intro b
  have he : convertBit (observedBits x i) = boolBitEquiv.symm (x i) := by
    change boolBitEquiv.symm (bitCode (bitCode.symm (x i))) = _
    rw [Equiv.apply_symm_apply]
  rw [← he]
  simp [responseMass]

def row (i : ι) (n : ℕ) : Program ι (Fin n → Bool) := series n (fun _ => symbol i)

theorem row_fixed (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ) (i : ι) :
    (row i n).Fixed p (observedBits x) (fun v => ∏ j, responseMass (p i)
      (boolBitEquiv.symm (x i)) (v j)) n := by
  have h := series_fixed (n := n) (fun _ => symbol i) p (observedBits x) _
    1 (fun _ => symbol_fixed i p x)
  rw [mul_one] at h
  exact h

variable [Fintype ι]

def word (ι : Type*) [Fintype ι] (n : ℕ) : Program ι (ι → Fin n → Bool) :=
  array (fun i => row i n)

theorem word_fixed (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ) :
    (word ι n).Fixed p (observedBits x) (wordObservationLaw p x n) (Fintype.card ι * n) := by
  have hw : wordObservationLaw p x n = FiniteCoordinateLaw.weight
      (fun i (v : Fin n → Bool) => ∏ j, responseMass (p i) (boolBitEquiv.symm (x i)) (v j)) := by
    funext u
    apply Finset.prod_congr rfl
    intro i _
    unfold coordinateTapeLaw FiniteProductLaw.weight
    apply Finset.prod_congr rfl
    intro j _
    change matchingWeight (p i) (Bool.xor (boolBitEquiv.symm (x i)) (u i j)) = _
    cases boolBitEquiv.symm (x i) <;> cases u i j <;> simp [matchingWeight,responseMass]
  rw [hw]
  exact array_fixed _ _ _ _ _ (row_fixed p x n)

def majority (ι : Type*) [Fintype ι] (n : ℕ) : Program ι (ι → ZMod 2) :=
  (word ι n).map binaryMajorityWord

theorem majority_eval (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ) (f : (ι → ZMod 2) → ℕ → ℝ) :
    (majority ι n).eval p (observedBits x) f =
      ∑ v, wordObservationLaw p x n v * f (binaryMajorityWord v) (Fintype.card ι * n) := by
  rw [majority,map_eval,word_fixed]

end Program

end
end PaperMath.Bridge
