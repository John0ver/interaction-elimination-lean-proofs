module

public import PaperMath.Common.MaskedRecords
public import PaperMath.Common.CoordinateRelabeling
public import PaperMath.Common.FixedScale
public import PaperMath.Common.LinearCharges

/-! The three geometric quantities of a repeated masked matrix are the
single-block values multiplied by the number of blocks. -/
@[expose] public section
namespace PaperMath.Masked
noncomputable section
open LinearStageExecution
open scoped Classical
variable {m r : ℕ} {κ : Type*}
variable (H : Matrix κ (Fin r) (ZMod 2)) (P : Mask m r κ)

abbrev residual (H : Matrix κ (Fin r) (ZMod 2)) :=
  tau 0 (orthogonal (rowSpace H) : Set (Fin r → ZMod 2))

abbrev spaces (m : ℕ) : Spaces (stage (m := m) (r := r)) :=
  fun j => rowSpace (current H j)

theorem reindex (j : Fin m) :
    rowSpace (current H j) =
      (rowSpace H).map (coordinateEquiv (coord r j).symm).toLinearMap := by
  unfold rowSpace
  rw [Submodule.map_span]
  apply congrArg (Submodule.span (ZMod 2))
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,rfl⟩
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,rfl⟩

theorem residual_reindex (j : Fin m) :
    tau 0 (orthogonal (rowSpace (current H j)) : Set (Block r j → ZMod 2)) = residual H := by
  rw [reindex,orthogonal_coordinateEquiv]
  change tau 0 (coordinateEquiv (coord r j).symm ''
    (orthogonal (rowSpace H) : Set (Fin r → ZMod 2))) = residual H
  simpa only [map_zero] using tau_coordinateEquiv (coord r j).symm 0
    (orthogonal (rowSpace H) : Set (Fin r → ZMod 2))

theorem cert_reindex (j : Fin m) {b : ℝ}
    (hb : IsCertificate 0 (orthogonal (rowSpace H) : Set (Fin r → ZMod 2)) (fun _ => b)) :
    IsCertificate 0 (orthogonal (rowSpace (current H j)) : Set (Block r j → ZMod 2))
      (fun _ => b) := by
  rw [reindex,orthogonal_coordinateEquiv]
  have h := certificate_coordinateEquiv (coord r j).symm hb
  rw [map_zero] at h
  exact h

theorem uniform_U : FixedLesson.U (stage (m := m) (r := r)) = m * residualScale r := by
  simp [FixedLesson.U,width]

theorem uniform_P : RankSums.P (stageWidth (stage (m := m) (r := r))) =
    m * ((r:ℝ) * Real.log ((r:ℝ)+1)) := by
  simp [RankSums.P,width]

theorem uniform_mass : mass (spaces H m) = m * residual H := by
  unfold mass spaces
  simp only [residual_reindex,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

variable [Fintype κ]

theorem uniform_size (hi : LinearIndependent (ZMod 2) H.row) :
    size (spaces H m) = ((m * Fintype.card κ : ℕ):ℝ) := by
  simp [size,spaces,current_dim H hi]

theorem phi_eq (hi : LinearIndependent (ZMod 2) H.row) :
    workflowPhi (records H P) stage = m * geometricF (rowSpace H) := by
  simp [workflowPhi,knowledge H P hi,reindex,geometricF_coordinateEquiv]

theorem psi_eq (hi : LinearIndependent (ZMod 2) H.row) :
    workflowG (records H P) stage = m * geometricG (rowSpace H) := by
  simp [workflowG,knowledge H P hi,reindex,geometricG_coordinateEquiv]

theorem residual_eq (hi : LinearIndependent (ZMod 2) H.row) :
    workflowTker (records H P) stage = m * residual H := by
  simp [workflowTker,knowledge H P hi,residual_reindex]

theorem nullity (hi : LinearIndependent (ZMod 2) H.row) :
    Fintype.card (Pos m r) - (records H P).rank = m * (r - Fintype.card κ) := by
  rw [card,rank H P hi,Nat.mul_sub]

end
end PaperMath.Masked
