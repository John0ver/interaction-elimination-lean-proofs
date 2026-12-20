module

public import PaperMath.Common.GraphBlockLesson
public import PaperMath.Common.GraphHidden

/-! L.4. Form each public compression matrix from the chosen graph basis. The actual masked record is compressed before the prefix is known. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {m : ℕ} (F : Family m r) (P : F.Checks)

def Family.combine (j : Fin m) : Mat (P j).bits (F.basis j).rows :=
  Classical.choose ((F.basis j).factor (P j))

theorem Family.combine_eq (j : Fin m) : (P j).H = F.combine P j * (F.basis j).Q :=
  Classical.choose_spec ((F.basis j).factor (P j))

def Family.checked : System m r where
  rows j := (P j).bits
  Q j := (P j).H
  independent j := (P j).independent
  mask j := F.combine P j * F.past j

theorem Family.rows_eq (j : Fin m) (k : Fin (P j).bits) :
    (F.checked P).records.row ⟨j,k⟩ =
      ∑ a : Fin (F.basis j).rows, F.combine P j k a • F.record.records.row ⟨j,a⟩ := by
  funext i
  rcases i with u|⟨l,x⟩
  · simp [Matrix.row,Family.checked,Family.record,System.records,Matrix.mul_apply,Finset.sum_apply]
  · by_cases he : l = j
    · subst l
      change (F.checked P).records ⟨j,k⟩ (.inr (j,x)) = _
      simp [Matrix.row,Family.checked,Family.record,System.records,F.combine_eq,Matrix.mul_apply,
        Finset.sum_apply]
    by_cases hl : l < j <;> simp [Matrix.row,Family.checked,Family.record,System.records,
      Matrix.mul_apply,Finset.sum_apply,he,hl]

theorem Family.legal : rowSpace (F.checked P).records ≤ rowSpace F.record.records := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,k⟩,rfl⟩
  rw [F.rows_eq P j k]
  exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨j,a⟩,rfl⟩))

theorem Family.entry (x : World m r → ZMod 2) (j : Fin m) (k : Fin (P j).bits) :
    (F.checked P).records.mulVec x ⟨j,k⟩ =
      (F.combine P j).mulVec (fun i => F.record.records.mulVec x ⟨j,i⟩) k := by
  change dotProduct ((F.checked P).records.row ⟨j,k⟩) x = _
  rw [F.rows_eq P j k]
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem Family.send (x : World m r → ZMod 2) (j : Fin m)
    (k : (F.checked P).Idx j.succ) :
    ((F.checked P).lesson (F.legal P)).recordMap (F.record.records.mulVec x) ⟨j.succ,k⟩ =
      (F.combine P j).mulVec (fun i => F.record.records.mulVec x ⟨j,i⟩)
        ((F.checked P).order j k) := by
  rw [System.labels]
  exact F.entry P x j _

theorem Family.recover (x y : World m r → ZMod 2) (j : Fin m)
    (k : (F.checked P).Idx j.succ)
    (hp : ∀ i, (time m r i).val < j.succ.val → y i = x i) :
    (F.combine P j).mulVec (fun i => F.record.records.mulVec x ⟨j,i⟩)
        ((F.checked P).order j k) -
      ((F.checked P).lesson (F.legal P)).offset j.succ y k =
      (P j).H.mulVec (fun i => x (.inr (j,i))) ((F.checked P).order j k) := by
  rw [← F.send P x j k]
  exact (F.checked P).decode (F.legal P) x y j k hp

end
end PaperMath.Graph
