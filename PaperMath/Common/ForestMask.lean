module

public import PaperMath.Common.MaskedLesson

/-! N.12. Prefix matrices with exactly jr columns for zero-based j. Extending the rows to all coordinates does not alter the expert record. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open scoped Classical
open Masked


namespace Prefix
variable {m r h : ℕ}

abbrev Past (r : ℕ) (j : Fin m) := Fin j.val × Fin r
abbrev Matrices (m r h : ℕ) := ∀ j : Fin m, Matrix (Fin h) (Past r j) (ZMod 2)

def embed (j : Fin m) (u : Past r j) : Pos m r :=
  (⟨u.1.val,u.1.isLt.trans j.isLt⟩,u.2)

theorem embed_injective (j : Fin m) : Function.Injective (embed (r := r) j) := by
  intro a b e
  exact Prod.ext (Fin.ext (congrArg (fun u : Pos m r => u.1.val) e)) (congrArg (fun u : Pos m r => u.2) e)

theorem past_card (j : Fin m) : Fintype.card (Past r j) = j.val * r := by simp [Past]

def extend (P : Matrices m r h) : Mask m r (Fin h) :=
  fun j a i => if h : i.1.val < j.val then P j a (⟨i.1.val,h⟩,i.2) else 0

def restrict (P : Mask m r (Fin h)) : Matrices m r h := fun j a u => P j a (embed j u)

theorem unchanged (Q : Matrix (Fin h) (Fin r) (ZMod 2)) (P : Mask m r (Fin h)) :
    records Q (extend (restrict P)) = records Q P := by
  ext a i
  unfold records
  split
  · rfl
  · split
    · rename_i hi
      exact dite_eq_left (show i.1.val < a.1.val from hi)
    · rfl

theorem offset (Q : Matrix (Fin h) (Fin r) (ZMod 2)) (P : Matrices m r h)
    (x : Pos m r → ZMod 2) (j : Fin m) (a : Fin h) :
    pastContribution stage j.val ((records Q (extend P)).row ⟨j,a⟩) x =
      (P j).mulVec (x ∘ embed j) a := by
  unfold pastContribution Matrix.mulVec dotProduct
  symm
  apply Fintype.sum_of_injective (embed j) (embed_injective j)
  · intro i hi
    have hn : ¬i.1.val < j.val := fun hl =>
      hi ⟨(⟨i.1.val,hl⟩,i.2),rfl⟩
    exact ite_eq_right hn
  · intro u
    have ht : (embed j u).1 < j := u.1.isLt
    have hv : (embed j u).1.val < j.val := ht
    simp only [stage,Matrix.row,Function.comp_apply,records,ite_eq_left hv,ite_eq_right ht.ne,ite_eq_left ht,
      extend,dite_eq_left hv]
    rfl

theorem equation_N12 (Q : Matrix (Fin h) (Fin r) (ZMod 2)) (P : Matrices m r h)
    (x : Pos m r → ZMod 2) (j : Fin m) :
    (fun a => (records Q (extend P)).mulVec x ⟨j,a⟩) =
      (P j).mulVec (x ∘ embed j) + Q.mulVec (fun i => x (j,i)) := by
  funext a
  rw [Pi.add_apply,← offset Q P x j a]
  exact sub_eq_iff_eq_add'.mp (remove_offset Q (extend P) j a x x (fun _ _ => rfl))

end Prefix

end
end PaperMath.Relational
