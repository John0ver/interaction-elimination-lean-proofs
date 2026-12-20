module

public import PaperMath.Common.CalibrationJob
public import PaperMath.Common.CalibrationLesson

/-! The optional calibration extension after F.47. No restriction is
placed on the original past-block coefficients. -/
@[expose] public section
namespace PaperMath.Calibration
noncomputable section
open Fees LinearStageExecution FixedLesson
open scoped Classical
variable {m r : ℕ} {γ : ℝ} (B : BCH.Setup m r γ)
    (C : BCH.Code r) (Q : Mask m r C.h) (a : Coeff m C.h)

theorem high_nullity (hr : 256 ≤ r) :
    Fintype.card (Pos m r) - (records C.H Q a).rank = 1+m*(r-C.h) ∧
    Fintype.card (Pos m r) ≤ 2 * (Fintype.card (Pos m r) - (records C.H Q a).rank) ∧
    Fintype.card (Pos m r) - (records C.H Q a).rank ≤ Fintype.card (Pos m r) := by
  rw [nullity C.H Q a C.independent,card]
  have hh := (C.appendix_F32 hr).2
  have ht := Nat.mul_le_mul_left m (show r ≤ 2 * (r-C.h) by omega)
  rw [mul_left_comm] at ht
  have := Nat.mul_le_mul_left m (Nat.sub_le r C.h)
  omega

theorem charge (hr : 1 ≤ r) :
    ∑ j, linearObjective (spaces C.H m j) ≤ 1 + 4 * (m:ℝ) * residualScale r := by
  rw [← cost_split,raw_size C.H C.independent,raw_mass]
  have hu := (add_le_add (le_refl (C.h:ℝ)) C.uniform).trans (C.cost hr)
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)]

theorem bounds :
    (job B C.H Q a).phi ≤ (job B C.H Q a).psi ∧
    (job B C.H Q a).psi ≤ 1 + 4 * (m:ℝ) * residualScale r ∧
    1 + 4 * (m:ℝ) * residualScale r ≤ 8 / Real.log 2 * Λ m r ∧
    8 / Real.log 2 * Λ m r ≤ L m r := by
  refine ⟨(job B C.H Q a).phi_le_psi,?_,U_bound m B.pos⟩
  change workflowG (records C.H Q a) stage ≤ _
  rw [psi C.H Q a C.independent]
  have h := (C.single_geometry B.pos).2.2.trans (C.cost B.pos)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)]

theorem regime : (job B C.H Q a).Regime := by
  obtain ⟨_,h1,h2,h3⟩ := bounds B C Q a
  exact regime_of_psi B C.H Q a C.independent (h1.trans (h2.trans h3))

theorem calibrated_lesson :
    let W := job B C.H Q a
    ∃ D : W.Scheme (spaces C.H m), D.lesson = raw C.H Q a C.independent ∧ D.Votes 0 ∧
      W.Performance D (1 + (m:ℝ)*residualScale r) ∧
      ∀ f b, W.LinearPresentation f b →
        γ * (1 + (m:ℝ) * residualScale r) / 1024 ≤ worst f ∧
        worst (W.schemeProfile D) ≤ 1024 * constant * worst f := by
  let W := job B C.H Q a
  have hp := matched B C.H Q a
  have ha : W.Access (1 + (m:ℝ)*residualScale r) :=
    W.access_of_regime hp (regime B C Q a) (by linarith only [(bounds B C Q a).2.1])
  have ht : 1 ≤ 1 + (m:ℝ)*residualScale r := by rw [← job_U B C.H Q a]; exact W.one_le_uSum
  obtain ⟨D,hd,hv,hp'⟩ := W.with_vote ht ha (spaces C.H m) (raw C.H Q a C.independent)
    0 first_width (zero_space C.H) ((charge (m := m) C B.pos).trans (by linarith))
  refine ⟨D,hd,hv,hp',?_⟩
  intro f b Z
  have hl := Z.U_lower hp.1 ha.1
  change γ * U (stage (r := r) (m := m)) / 1024 ≤ worst f at hl
  rw [residual_sum] at hl
  have hu : worst (W.schemeProfile D) ≤ constant * γ * (1 + (m:ℝ)*residualScale r) :=
    Workflow.Performance.worst_le W hp'
  exact ⟨hl,by linarith only [hu,mul_le_mul_of_nonneg_left hl constant_pos.le]⟩

end
end PaperMath.Calibration
