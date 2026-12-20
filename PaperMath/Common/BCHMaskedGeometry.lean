module

public import PaperMath.Common.MaskedLesson
public import PaperMath.Common.BCHRank

/-! F.41 and the BCH part of I.4–I.6. Both the actual uniform
certificate on every nonempty fiber and its mass are retained. -/
@[expose] public section
namespace PaperMath.BCH.Code
noncomputable section
open Masked LinearStageExecution LinearStageLessons
open scoped Classical
variable {r m : ℕ} (C : Code r) (P : Mask m r (Fin C.h))

theorem uniform : Masked.residual C.H ≤ (r:ℝ)/distance r := by
  have h := tau_le_certificate C.space.2.2
  simpa [Masked.residual,certificateMass,div_eq_mul_inv] using h

theorem single_geometry (hr : 1 ≤ r) :
    Real.sqrt r / 4 ≤ geometricF (rowSpace C.H) ∧
    geometricF (rowSpace C.H) ≤ geometricG (rowSpace C.H) ∧
    geometricG (rowSpace C.H) ≤ (C.h:ℝ) + (r:ℝ)/distance r := by
  refine ⟨?_,geometricF_le_geometricG _,?_⟩
  · simpa using sqrt_quarter_le_geometricF (rowSpace C.H) (by simpa using hr)
  · apply (geometricG_le (le_refl (rowSpace C.H))).trans
    unfold linearObjective
    rw [C.dim]
    exact add_le_add le_rfl C.uniform

theorem appendix_F41 (hr : 1 ≤ r) :
    (m:ℝ) * Real.sqrt r / 4 ≤ workflowPhi (records C.H P) stage ∧
    workflowPhi (records C.H P) stage ≤ workflowG (records C.H P) stage ∧
    workflowG (records C.H P) stage ≤ m * ((C.h:ℝ) + (r:ℝ)/distance r) ∧
    m * ((C.h:ℝ) + (r:ℝ)/distance r) ≤ 4 * m * residualScale r := by
  rw [phi_eq C.H P C.independent,psi_eq C.H P C.independent,mul_div_assoc]
  obtain ⟨ha,hb,hc⟩ := C.single_geometry hr
  have hn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_left ha hn,mul_le_mul_of_nonneg_left hb hn,
    mul_le_mul_of_nonneg_left hc hn,by linarith only [mul_le_mul_of_nonneg_left (C.cost hr) hn]⟩

theorem high_nullity (hr : 256 ≤ r) :
    (records C.H P).rank = m * C.h ∧
    Fintype.card (Pos m r) - (records C.H P).rank = m * (r - C.h) ∧
    m*r ≤ 2 * (Fintype.card (Pos m r) - (records C.H P).rank) ∧
    Fintype.card (Pos m r) - (records C.H P).rank ≤ m*r := by
  rw [nullity C.H P C.independent,Masked.rank C.H P C.independent,Fintype.card_fin]
  have hh := (C.appendix_F32 hr).2
  refine ⟨rfl,rfl,?_,Nat.mul_le_mul_left _ (Nat.sub_le _ _)⟩
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem fiber_certificate (D : Data (records C.H P) stage (spaces C.H m))
    (j : Fin m) (label y) {z} (hz : z ∈ D.cell j label y) :
    IsCertificate z (D.cell j label y) (fun _ => (1:ℝ)/distance r) := by
  have hb := cert_reindex C.H j C.space.2.2
  have he : rowSpace (D.currentMatrix j) = rowSpace (current C.H j) := D.span_eq j
  rw [← he,orthogonal_rowSpace] at hb
  have hc := (certificate_translate_iff 0 z
    (LinearMap.ker (D.currentMatrix j).mulVecLin : Set (Block r j → ZMod 2))
      (fun _ => (1:ℝ)/distance r)).mpr hb
  rw [zero_add] at hc
  unfold Data.cell
  rw [fiber_eq_translated_kernel _ (show (D.currentMatrix j).mulVec z =
    label - D.offset j y from hz)]
  exact hc

theorem charge (hr : 1 ≤ r) :
    ∑ j, linearObjective (spaces C.H m j) ≤ 4 * ((m:ℝ) * residualScale r) := by
  rw [← cost_split,uniform_size C.H C.independent,uniform_mass,Fintype.card_fin,Nat.cast_mul]
  have hu := (add_le_add (le_refl (C.h:ℝ)) C.uniform).trans (C.cost hr)
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)]

end
end PaperMath.BCH.Code
