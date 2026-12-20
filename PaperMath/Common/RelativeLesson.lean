module

public import PaperMath.Common.RelativeFirst

/-! F.14–F.16. Independent global rows in their public block order. The first stage uses an even check on the whole block. All other stages use one past coefficient. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH LinearStageExecution LinearStageLessons
variable {m r : ℕ}

variable (C : Code r) (B : Code (r+1))

def V (m : ℕ) : Spaces (time m r) :=
  fun j => if j = 0 then rowSpace (current (firstCheck C) j) else rowSpace (current B.H j)

theorem at_zero (m : ℕ) : V C B m 0 = rowSpace (current (firstCheck C) 0) := ite_eq_left rfl

theorem at_succ (j : Fin m) : V C B m j.succ = rowSpace (current B.H j.succ) :=
  ite_eq_right (Fin.succ_ne_zero _)

theorem dim_zero (m : ℕ) : Module.finrank (ZMod 2) (V C B m 0) = C.h := by
  rw [at_zero,current_dim _ (first_independent C), Fintype.card_fin]

theorem dim_succ (j : Fin m) : Module.finrank (ZMod 2) (V C B m j.succ) = B.h := by
  rw [at_succ,current_dim _ B.independent,Fintype.card_fin]

abbrev Idx (j : Fin (m+1)) := Fin (Module.finrank (ZMod 2) (V C B m j))
def ord0 (m : ℕ) : Idx C B (0 : Fin (m+1)) ≃ Fin C.h := finCongr (dim_zero C B m)
def ordS (j : Fin m) : Idx C B j.succ ≃ Fin B.h := finCongr (dim_succ C B j)

def lifted : ∀ j : Fin (m+1), Idx C B j → World m r → ZMod 2 :=
  Fin.cases (motive := fun j => Idx C B j → World m r → ZMod 2)
    (fun i => embed 0 ((firstCheck C).row (ord0 C B m i)))
    (fun j i => extend j.succ (B.H.row (ordS C B j i)))

theorem lift0 (i : Idx C B (0 : Fin (m+1))) :
    lifted C B 0 i = embed 0 ((firstCheck C).row (ord0 C B m i)) := by
  simp [lifted]

theorem liftS (j : Fin m) (i : Idx C B j.succ) :
    lifted C B j.succ i = extend j.succ (B.H.row (ordS C B j i)) := by
  simp [lifted]

theorem legal_lift (j : Fin (m+1)) (i : Idx C B j) :
    lifted C B j i ∈ prefixKnowledge (rowSpace (A m r)) (time m r) (j.val+1) := by
  cases j using Fin.cases with
  | zero => rw [lift0]; exact known_embed _ (first_even C _)
  | succ j => rw [liftS]; exact known_extend _ _

theorem cur0 (i : Idx C B (0 : Fin (m+1))) :
    currentRestriction (time m r) 0 (lifted C B 0 i) =
      (current (firstCheck C) (0 : Fin (m+1))).row (ord0 C B m i) := by
  rw [lift0]
  exact restrict_embed (0 : Fin (m+1)) _

theorem curS (j : Fin m) (i : Idx C B j.succ) :
    currentRestriction (time m r) j.succ.val (lifted C B j.succ i) =
      (current B.H j.succ).row (ordS C B j i) := by
  rw [liftS]
  exact restrict_extend j _

theorem ordered_span {α β ι : Type} (H : Matrix α ι (ZMod 2))
    (T : Matrix β ι (ZMod 2)) (e : β ≃ α) (he : ∀ i, T.row i = H.row (e i)) :
    rowSpace T = rowSpace H := by
  apply congrArg (Submodule.span (ZMod 2))
  ext v
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,(he k).symm⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨b,rfl⟩ := e.surjective k
    exact ⟨b,he b⟩

def lesson (m : ℕ) : Data (A m r) (time m r) (V C B m) where
  lifted := lifted C B
  known := legal_lift C B
  independent := by
    intro j
    cases j using Fin.cases with
    | zero =>
      change LinearIndependent (ZMod 2)
        (fun i : Idx C B (0 : Fin (m+1)) => currentRestriction (time m r) 0 (lifted C B 0 i))
      simp_rw [cur0]
      exact (current_independent _ (first_independent C) 0).comp _ (ord0 C B m).injective
    | succ j =>
      simp_rw [curS]
      exact (current_independent _ B.independent j.succ).comp _ (ordS C B j).injective
  span_eq := by
    intro j
    cases j using Fin.cases with
    | zero =>
      exact (ordered_span _ _ (ord0 C B m) (cur0 C B)).trans (at_zero C B m).symm
    | succ j =>
      exact (ordered_span _ _ (ordS C B j) (curS C B j)).trans (at_succ C B j).symm

theorem length (m : ℕ) :
    (∑ j, Module.finrank (ZMod 2) (V C B m j)) = C.h + m*B.h := by
  rw [Fin.sum_univ_succ,dim_zero C B m]
  congr 1
  exact (Finset.sum_congr (s₁ := Finset.univ) (g := fun _ : Fin m => B.h)
    rfl (fun j _ => dim_succ C B j)).trans (by simp)

theorem real_length (m : ℕ) : size (V C B m) = C.h + m*B.h := by
  rw [size,length C B m,Nat.cast_add,Nat.cast_mul]

theorem global_rows (m : ℕ) :
    LinearIndependent (ZMod 2) (lesson C B m).matrix.row ∧
    rowSpace (lesson C B m).matrix ≤ rowSpace (A m r) ∧
    (lesson C B m).matrix.rank = C.h + m*B.h :=
  ⟨(lesson C B m).matrix_independent,(lesson C B m).matrix_legal,
    (lesson C B m).matrix_rank.trans (length C B m)⟩

end
end PaperMath.Relative
