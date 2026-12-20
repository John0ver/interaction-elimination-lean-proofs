module

public import PaperMath.Common.RelativeStage
public import PaperMath.Common.BCHMaskedGeometry
public import PaperMath.Common.BCHRank

/-! F.13–F.15. The parity at the anchor makes every first row available. Restricting to its tail proves independence. A unit anchor weight and the tail certificate cover the two possible kinds of nonzero differences. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH
variable {m r : ℕ}

variable (C : Code r)

def firstCheck : Matrix (Fin C.h) (Fin (r+1)) (ZMod 2) :=
  fun i => Fin.cons (α := fun _ : Fin (r+1) => ZMod 2) (∑ k, C.H i k) (C.H.row i)

theorem first_even (i : Fin C.h) : ∑ k, (firstCheck C).row i k = 0 := by
  simp only [Fin.sum_univ_succ,Matrix.row,firstCheck,Fin.cons_zero,Fin.cons_succ,
    CharTwo.add_self_eq_zero]

theorem first_independent : LinearIndependent (ZMod 2) (firstCheck C).row := by
  apply LinearIndependent.of_comp (LinearMap.funLeft (ZMod 2) (ZMod 2) (@Fin.succ r))
  have h : ⇑(LinearMap.funLeft (ZMod 2) (ZMod 2) (@Fin.succ r)) ∘
      (firstCheck C).row = C.H.row := by
    funext i k
    change firstCheck C i k.succ = C.H i k
    rw [firstCheck,Fin.cons_succ]
    rfl
  rw [h]
  exact C.independent

def shifted (x : Vector (r+1)) : Vector r := fun i => x i.succ + x 0

theorem first_syndrome (x : Vector (r+1)) :
    (firstCheck C).mulVec x = C.H.mulVec (shifted x) := by
  funext i
  simp only [Matrix.mulVec_apply,Matrix.row,dotProduct,Fin.sum_univ_succ,firstCheck,
    Fin.cons_zero,Fin.cons_succ,shifted,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  exact add_comm _ _

def firstWeights (r : ℕ) : Fin (r+1) → ℝ :=
  Fin.cons (α := fun _ : Fin (r+1) => ℝ) 1 (fun _ => 1 / distance r)

theorem first_nonneg (i : Fin (r+1)) : 0 ≤ firstWeights r i := by
  cases i using Fin.cases with
  | zero => simp [firstWeights]
  | succ i => simp only [firstWeights,Fin.cons_succ]; positivity

theorem first_mass (r : ℕ) : certificateMass (firstWeights r) = 1 + (r:ℝ)/distance r := by
  simp [certificateMass,Fin.sum_univ_succ,firstWeights,div_eq_mul_inv]

theorem first_certificate :
    IsCertificate 0 (orthogonal (rowSpace (firstCheck C)) : Set (Vector (r+1))) (firstWeights r) := by
  refine ⟨first_nonneg,?_⟩
  intro y hy hne
  by_cases h0 : y 0 = 0
  · have ht : shifted y ≠ 0 := by
      intro he
      apply hne
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ i => simpa [shifted,h0] using congrFun he i
    have hk : shifted y ∈ orthogonal (rowSpace C.H) := by
      rw [orthogonal_rowSpace] at hy ⊢
      change (firstCheck C).mulVec y = 0 at hy
      rw [first_syndrome] at hy
      exact hy
    have hh := C.space.2.2.2 _ hk ht
    simp only [differingCoordinates,Finset.sum_filter,Pi.zero_apply,shifted,h0,add_zero] at hh
    simpa only [differingCoordinates,Finset.sum_filter,Fin.sum_univ_succ,Pi.zero_apply,
      firstWeights,Fin.cons_succ,h0,ne_eq,not_true_eq_false,ite_false,zero_add] using hh
  · have hm : (0 : Fin (r+1)) ∈ differingCoordinates 0 y := by
      simp [differingCoordinates,Ne.symm h0]
    calc
      1 = firstWeights r 0 := by simp [firstWeights]
      _ ≤ _ := Finset.single_le_sum (fun i _ => first_nonneg i) hm

theorem first_residual : residual (firstCheck C) ≤ 1 + (r:ℝ)/distance r :=
  (tau_le_certificate (first_certificate C)).trans_eq (first_mass r)

end
end PaperMath.Relative
