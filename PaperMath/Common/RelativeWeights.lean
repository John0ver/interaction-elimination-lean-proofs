module

public import PaperMath.Common.RelativeLesson
public import PaperMath.Common.RelativePrices

/-! F.15–F.17. The prescribed weights work at every root of every nonempty label fiber. The sum retains the leading one even when there are no later blocks. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH LinearStageExecution LinearStageLessons
variable {m r : ℕ}

variable (C : Code r) (B : Code (r+1))

def weights (j : Fin (m+1)) : Block (r+1) j → ℝ :=
  if j = 0 then coordinateEquiv (coord (r+1) j).symm (firstWeights r)
  else fun _ => 1 / distance (r+1)

theorem weights_ker (j : Fin (m+1)) :
    IsCertificate 0 (orthogonal (V C B m j) : Set (Block (r+1) j → ZMod 2))
      (weights (r := r) j) := by
  cases j using Fin.cases with
  | zero =>
    rw [at_zero,weights,ite_eq_left rfl,reindex,orthogonal_coordinateEquiv]
    have h := certificate_coordinateEquiv (coord (r+1) (0 : Fin (m+1))).symm (first_certificate C)
    rw [map_zero] at h
    exact h
  | succ j =>
    rw [at_succ,weights,ite_eq_right (Fin.succ_ne_zero _)]
    exact cert_reindex B.H j.succ B.space.2.2

theorem affine_weights (j : Fin (m+1)) (label y) {z}
    (hz : z ∈ (lesson C B m).cell j label y) :
    IsCertificate z ((lesson C B m).cell j label y) (weights (r := r) j) := by
  let D := lesson C B m
  have hb := weights_ker C B j
  have he : rowSpace (D.currentMatrix j) = V C B m j := D.span_eq j
  rw [← he,orthogonal_rowSpace] at hb
  have hc := (certificate_translate_iff 0 z _ _).mpr hb
  rw [zero_add] at hc
  change IsCertificate z (D.cell j label y) _
  unfold Data.cell
  rw [fiber_eq_translated_kernel _ (show (D.currentMatrix j).mulVec z =
    label - D.offset j y from hz)]
  exact hc

def total (m r : ℕ) : ℝ :=
  1 + (r:ℝ)/distance r + m * (((r+1:ℕ):ℝ)/distance (r+1))

theorem total_eq (m r : ℕ) :
    (∑ j : Fin (m+1), certificateMass (weights (r := r) j)) = total m r := by
  rw [Fin.sum_univ_succ]
  simp only [weights,ite_true,Fin.succ_ne_zero,ite_false,
    certificateMass_coordinateEquiv,first_mass]
  have he (j : Fin m) : certificateMass (fun _ : Block (r+1) j.succ =>
      (1:ℝ) / distance (r+1)) = ((r+1:ℕ):ℝ) / distance (r+1) := by
    rw [certificateMass,Finset.sum_const,Finset.card_univ,
      show Fintype.card (Block (r+1) j.succ) = r+1 from width j.succ,nsmul_eq_mul]
    ring
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,total]

theorem mass_bound (m : ℕ) : mass (V C B m) ≤ total m r := by
  rw [← total_eq]
  exact Finset.sum_le_sum fun j _ => tau_le_certificate (weights_ker C B j)

theorem aggregate (m : ℕ) (hr : 16 ≤ r+1) :
    size (V C B m) + total m r ≤ 1 + 4 * (job m hr).uSum := by
  have ha := (C.cost (by omega : 1 ≤ r)).trans
    (mul_le_mul_of_nonneg_left (scale_mono (Nat.le_succ r)) (by norm_num))
  have hb := mul_le_mul_of_nonneg_left (B.cost (Nat.succ_pos r)) (Nat.cast_nonneg (α := ℝ) m)
  rw [real_length,total,u_eq,Nat.cast_add m 1,Nat.cast_one]
  linarith only [ha,hb]

theorem charge (m : ℕ) (hr : 16 ≤ r+1) :
    (∑ j, linearObjective (V C B m j)) ≤ 4 * (2 * (job m hr).uSum) := by
  rw [← cost_split]
  exact ((add_le_add le_rfl (mass_bound C B m)).trans (aggregate C B m hr)).trans
    (by linarith only [(job m hr).one_le_uSum])

end
end PaperMath.Relative
