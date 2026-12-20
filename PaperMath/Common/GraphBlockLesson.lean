module

public import PaperMath.Common.GraphBlock

/-! L.4. Fixed linear lessons for varying current blocks. The initial label is empty and the last nonzero block argument proves independence across stages. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open LinearStageExecution LinearStageLessons
variable {m : ℕ} {ρ : Type} (T : System m r)

abbrev System.Idx (j : Fin (m+1)) := Fin (Module.finrank (ZMod 2) (T.spaces j))

theorem System.empty : IsEmpty (T.Idx 0) :=
  ⟨fun i => Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt T.dim_zero)⟩

def System.order (j : Fin m) : T.Idx j.succ ≃ Fin (T.rows j) := finCongr (T.dim j)

def System.index : ∀ j : Fin (m+1), T.Idx j → T.Rows :=
  Fin.cases (fun i => (T.empty.false i).elim) (fun j k => ⟨j,T.order j k⟩)

theorem System.index_succ (j : Fin m) (i : T.Idx j.succ) :
    T.index j.succ i = ⟨j,T.order j i⟩ := by
  unfold System.index
  rw [Fin.cases_succ]

variable {A : Matrix ρ (World m r) (ZMod 2)}

def System.lesson (hl : rowSpace T.records ≤ rowSpace A) : Data A (time m r) T.spaces where
  lifted j k := T.records.row (T.index j k)
  known := by
    intro j
    cases j using Fin.cases with
    | zero => exact fun i => (T.empty.false i).elim
    | succ j =>
      intro i
      rw [T.index_succ]
      have h := T.known j (T.order j i)
      exact ⟨hl h.1,h.2⟩
  independent := by
    intro j
    cases j using Fin.cases with
    | zero =>
      let : IsEmpty (T.Idx 0) := T.empty
      exact linearIndependent_empty_type
    | succ j =>
      simp_rw [T.index_succ,T.restriction]
      exact (Calibration.current_independent (T.Q j) (T.independent j) j).comp _
        (T.order j).injective
  span_eq := by
    intro j
    cases j using Fin.cases with
    | zero =>
      let : IsEmpty (T.Idx 0) := T.empty
      refine Eq.trans ?_ T.zero.symm
      exact (congrArg (Submodule.span (ZMod 2)) (Set.range_eq_empty _)).trans
        Submodule.span_empty
    | succ j =>
      refine Eq.trans ?_ (T.succ j).symm
      have he (k : T.Idx j.succ) :
          (fun i : Calibration.Block r j.succ => T.records.row (T.index j.succ k) i.val) =
            (Calibration.current (T.Q j) j).row (T.order j k) := by
        rw [T.index_succ]
        exact T.restriction j _
      apply congrArg (Submodule.span (ZMod 2))
      ext x
      constructor
      · rintro ⟨k,rfl⟩; exact ⟨_,(he k).symm⟩
      · rintro ⟨k,rfl⟩
        obtain ⟨i,rfl⟩ := (T.order j).surjective k
        exact ⟨i,he i⟩

theorem System.labels (hl : rowSpace T.records ≤ rowSpace A)
    (x : World m r → ZMod 2) (j : Fin m) (i : T.Idx j.succ) :
    (T.lesson hl).recordMap (A.mulVec x) ⟨j.succ,i⟩ = T.records.mulVec x ⟨j,T.order j i⟩ := by
  rw [Data.record_factorization]
  change T.records.mulVec x (T.index j.succ i) = _
  rw [T.index_succ]

theorem System.decode (hl : rowSpace T.records ≤ rowSpace A)
    (x y : World m r → ZMod 2) (j : Fin m) (i : T.Idx j.succ)
    (hp : ∀ l, (time m r l).val < j.succ.val → y l = x l) :
    (T.lesson hl).recordMap (A.mulVec x) ⟨j.succ,i⟩ - (T.lesson hl).offset j.succ y i =
      (T.Q j).mulVec (fun a => x (.inr (j,a))) (T.order j i) := by
  rw [T.labels]
  change _ - pastContribution _ _ (T.records.row (T.index j.succ i)) _ = _
  rw [T.index_succ]
  exact T.remove_offset x y j _ hp

end
end PaperMath.Graph
