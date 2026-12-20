module

public import PaperMath.Common.RelativeLesson

/-! F.14 and F.16 for the actual labels. Decoding the current syndrome only needs the anchor value from the past. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH LinearStageExecution LinearStageLessons
variable {m r : ℕ}

variable (C : Code r) (B : Code (r+1))

theorem first_label (x : World m r → ZMod 2) (i : Idx C B (0 : Fin (m+1))) :
    (lesson C B m).recordMap ((A m r).mulVec x) ⟨0,i⟩ =
      C.H.mulVec (fun t => x (0,t.succ) + x (anchor m r)) (ord0 C B m i) := by
  rw [Data.record_factorization]
  change dotProduct (lifted C B 0 i) x = _
  rw [lift0,dot_embed]
  exact congrFun (first_syndrome C (slice 0 x)) (ord0 C B m i)

theorem later_label (x : World m r → ZMod 2) (j : Fin m) (i : Idx C B j.succ) :
    (lesson C B m).recordMap ((A m r).mulVec x) ⟨j.succ,i⟩ =
      B.H.mulVec (slice j.succ x) (ordS C B j i) +
        B.H.mulVec 1 (ordS C B j i) * x (anchor m r) := by
  rw [Data.record_factorization]
  change dotProduct (lifted C B j.succ i) x = _
  rw [liftS,dot_extend]
  simp [Matrix.mulVec_apply,dotProduct]

theorem unmask (x y : World m r → ZMod 2) (j : Fin m) (i : Idx C B j.succ)
    (ha : y (anchor m r) = x (anchor m r)) :
    (lesson C B m).recordMap ((A m r).mulVec x) ⟨j.succ,i⟩ -
      B.H.mulVec 1 (ordS C B j i) * y (anchor m r) =
      B.H.mulVec (slice j.succ x) (ordS C B j i) := by
  rw [later_label,ha,add_sub_cancel_right]

theorem current_syndrome (x y : World m r → ZMod 2) (j : Fin m) (i : Idx C B j.succ)
    (hp : ∀ t, (time m r t).val < j.succ.val → y t = x t) :
    (lesson C B m).recordMap ((A m r).mulVec x) ⟨j.succ,i⟩ -
      (lesson C B m).offset j.succ y i =
      B.H.mulVec (slice j.succ x) (ordS C B j i) := by
  rw [Data.record_factorization]
  change dotProduct (lifted C B j.succ i) x -
    pastContribution (time m r) j.succ.val (lifted C B j.succ i) y = _
  rw [lifted_value_split _ _ (legal_lift C B j.succ i).2,
    pastContribution_eq_of_prefix_eq _ _ _ x y hp,add_sub_cancel_left,curS]
  exact Fintype.sum_equiv (coord _ j.succ) _ _ (fun t => by
    obtain ⟨⟨a,b⟩,ht⟩ := t
    obtain rfl : a = j.succ := Fin.ext ht
    rfl)

theorem offset_eq (y : World m r → ZMod 2) (j : Fin m) (i : Idx C B j.succ) :
    (lesson C B m).offset j.succ y i = B.H.mulVec 1 (ordS C B j i) * y (anchor m r) := by
  have he := (current_syndrome C B y y j i (fun _ _ => rfl)).trans
    (unmask C B y y j i rfl).symm
  have hh := congrArg (fun t => (lesson C B m).recordMap ((A m r).mulVec y) ⟨j.succ,i⟩ - t) he
  simpa only [sub_sub_cancel] using hh

end
end PaperMath.Relative
