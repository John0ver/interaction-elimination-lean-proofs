module

public import PaperMath.Appendix.J3

/-! J.23 with the exact positive shift, the diagonal scaling and the column reversal. -/
@[expose] public section
namespace PaperMath.PowerLocator
noncomputable section
open scoped Classical
variable {ι K : Type*} [Field K] {S : ℕ → K} {t : ℕ} {a : ι → K} {s : Finset ι}

/-- J.23, where j and ℓ are represented by their zero-based indices. -/
def coefficientMatrix (S : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun j l => S (n + (j.val+1) - (l.val+1))

theorem appendix_J23_entries (hS : Represents S t a s) (hs : s.card ≤ t)
    (j l : Fin s.card) :
    coefficientMatrix S s.card j l =
      ∑ i ∈ s, a i ^ (j.val+1) * a i ^ (s.card-(l.val+1)) := by
  unfold coefficientMatrix
  rw [hS _ (by omega) (by omega),supportPowerSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_add,show s.card + (j.val+1) - (l.val+1) =
      j.val+1+(s.card-(l.val+1)) by omega]

theorem appendix_J23_columns (hS : Represents S t a s) (hs : s.card ≤ t) :
    coefficientMatrix S s.card =
      (momentMatrix (fun i => a (s.equivFin.symm i))).submatrix id Fin.revPerm := by
  ext j l
  rw [appendix_J23_entries hS hs]
  change _ = ∑ i : Fin s.card, a (s.equivFin.symm i) ^ (j.val+1+l.rev.val)
  rw [← Finset.sum_attach s (fun i => a i ^ (j.val+1) * a i ^ (s.card-(l.val+1)))]
  symm
  apply Fintype.sum_equiv s.equivFin.symm
  intro i
  rw [Fin.val_rev,pow_add]

theorem appendix_J23_factorization (hS : Represents S t a s) (hs : s.card ≤ t) :
    let b : Fin s.card → K := fun i => a (s.equivFin.symm i)
    let V := Matrix.vandermonde b
    coefficientMatrix S s.card =
      V.transpose * Matrix.diagonal b * V.submatrix id Fin.revPerm := by
  intro b V
  rw [appendix_J23_columns hS hs]
  ext j l
  rw [Matrix.mul_apply]
  change (∑ i, b i ^ (j.val+1+l.rev.val)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.submatrix_apply]
  change b i ^ (j.val+1+l.rev.val) = b i ^ j.val * b i * b i ^ l.rev.val
  rw [pow_add,pow_succ]

theorem appendix_J23_invertible (hS : Represents S t a s) (hs : s.card ≤ t)
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) :
    IsUnit (coefficientMatrix S s.card) := by
  let b := fun i => a (s.equivFin.symm i)
  have hb : Function.Injective b := fun _ _ h =>
    s.equivFin.symm.injective (Subtype.ext (ha h))
  rw [← Matrix.mulVec_injective_iff_isUnit,appendix_J23_columns hS hs]
  intro u v huv
  rw [Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv] at huv
  have hx : u ∘ Fin.revPerm.symm = v ∘ Fin.revPerm.symm :=
    momentMatrix_injective b hb (fun _ => hne _) huv
  funext i
  simpa using congrFun hx (Fin.revPerm i)

end
end PaperMath.PowerLocator
