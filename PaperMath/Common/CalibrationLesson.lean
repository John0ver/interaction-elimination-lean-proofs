module

public import PaperMath.Common.CalibrationGeometry
public import PaperMath.Common.CalibrationParity

/-! The calibrated raw lesson uses each given masked record once.
The initial stage has an empty label. Later offsets require only the
already recovered prefix. -/
@[expose] public section
namespace PaperMath.Calibration
noncomputable section
open LinearStageExecution LinearStageLessons
open scoped Classical
variable {r m h : ℕ} (H : Matrix (Fin h) (Fin r) (ZMod 2))
  (P : Mask m r h) (a : Coeff m h) (hi : LinearIndependent (ZMod 2) H.row)

abbrev Idx (j : Fin (m+1)) := Fin (Module.finrank (ZMod 2) (spaces H m j))

theorem first_zero : Module.finrank (ZMod 2) (spaces H m 0) = 0 := by
  rw [zero_space]; exact finrank_bot _ _

theorem empty : IsEmpty (Idx H (m := m) 0) :=
  ⟨fun i => Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt (first_zero H))⟩

include hi in
theorem dim (j : Fin m) : Module.finrank (ZMod 2) (spaces H m j.succ) = h := by
  rw [succ_space,current_dim H hi]

def order (hi : LinearIndependent (ZMod 2) H.row) (j : Fin m) :
    Idx H j.succ ≃ Fin h := finCongr (dim H hi j)

def index (hi : LinearIndependent (ZMod 2) H.row) :
    ∀ j : Fin (m+1), Idx H j → Rows m h :=
  Fin.cases (fun i => (empty H).false i |>.elim)
    (fun j i => ⟨j,order H hi j i⟩)

theorem index_succ (j : Fin m) (i : Idx H j.succ) :
    index H hi j.succ i = ⟨j,order H hi j i⟩ := by
  unfold index
  rw [Fin.cases_succ]

def raw (hi : LinearIndependent (ZMod 2) H.row) :
    Data (records H P a) stage (spaces H m) where
  lifted j i := (records H P a).row (index H hi j i)
  known := by
    intro j i
    cases j using Fin.cases with
    | zero => exact ((empty H).false i).elim
    | succ j => rw [index_succ]; exact known H P a j _
  independent := by
    intro j
    cases j using Fin.cases with
    | zero =>
      let : IsEmpty (Idx H (m := m) 0) := empty H
      exact linearIndependent_empty_type
    | succ j =>
      simp_rw [index_succ,restriction]
      exact (current_independent H hi j).comp _ (order H hi j).injective
  span_eq := by
    intro j
    cases j using Fin.cases with
    | zero =>
      let : IsEmpty (Idx H (m := m) 0) := empty H
      refine Eq.trans ?_ (zero_space H).symm
      exact (congrArg (Submodule.span (ZMod 2)) (Set.range_eq_empty _)).trans
        Submodule.span_empty
    | succ j =>
      refine Eq.trans ?_ (succ_space H j).symm
      have he (k : Idx H j.succ) :
          (fun i : Block r j.succ => (records H P a).row (index H hi j.succ k) i.val) =
            (current H j).row (order H hi j k) := by
        rw [index_succ]
        exact restriction H P a j _
      apply congrArg (Submodule.span (ZMod 2))
      ext x
      constructor
      · rintro ⟨k,rfl⟩; exact ⟨_,(he k).symm⟩
      · rintro ⟨k,rfl⟩
        obtain ⟨i,rfl⟩ := (order H hi j).surjective k
        exact ⟨i,he i⟩

theorem labels (x : Pos m r → ZMod 2) (j : Fin m) (i : Idx H j.succ) :
    (raw H P a hi).recordMap ((records H P a).mulVec x) ⟨j.succ,i⟩ =
      (records H P a).mulVec x ⟨j,order H hi j i⟩ := by
  rw [Data.record_factorization]
  change (records H P a).mulVec x (index H hi j.succ i) = _
  rw [index_succ]

include hi in
theorem raw_size : LinearStageExecution.size (spaces H m) = (m:ℝ)*h := by
  rw [LinearStageExecution.size,Fin.sum_univ_succ,first_zero,zero_add,
    Finset.sum_congr rfl (fun j _ => dim H hi j)]
  simp

theorem raw_mass : mass (spaces H m) = 1 + (m:ℝ)*Masked.residual H := by
  apply batch_sum
  · rw [zero_space,orthogonal_bot,Submodule.top_coe,tau_univ,first_card,Nat.cast_one]
  · intro j
    rw [succ_space]; exact residual_reindex H j

end
end PaperMath.Calibration
