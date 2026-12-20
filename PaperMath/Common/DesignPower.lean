module

public import PaperMath.Theorem41
public import PaperMath.Appendix.A3

/-! N.1. If acquisition dominates the full-block square-root term, the power-check lesson is within a universal factor of every interactive transcript and hence of both comparison classes. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open Fees Complete Correction JIsolation FixedLesson
variable {R : ℕ} {ρ : Type*}

variable (W : Workflow (Fin R) ρ 1)
  (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched)
  (hl : Real.log R ≤ W.L) (ha : residualScale R ≤ acquisition R W.L)

include ha in
theorem dominates : linear W ≤ 4 * nonlinear W := by
  have hr : 16 ≤ R := by simpa using W.large
  have hf : 0 ≤ fullF R := (Acquisition.F_pos (R := R) (by omega)).le
  have hg : G R ≤ 3 * residualScale R := (appendix_A3 R ⊤ (by omega)).2.2.1.2
  have h : G R + acquisition R W.L ≤ 4 * (fullF R + acquisition R W.L) := by
    linarith only [hg,ha,hf]
  unfold linear nonlinear
  linarith only [mul_le_mul_of_nonneg_left h W.γpos.le]

include hm he hp hl ha

theorem power_against_every :
    ∃ (B : PowerRows R (radius R (precision W.δ))) (P : Lesson (Fin R) W.p W.δ),
      P.bits = B.h ∧ HEq P.H B.H ∧ P.Reliable ∧ P.Capped (hardCap R W.L) ∧
      worst (lessonProfile W P) ≤ 2^48 * nonlinear W ∧
      ∀ f b, W.Presentation f b → worst (lessonProfile W P) ≤ 2^63 * worst f := by
  have hr : 16 ≤ R := by simpa using W.large
  obtain ⟨B,P,h1,h2,_,h3,h4,h5⟩ :=
    appendix_J29 hr W.noise W.δpos he W.wpos.le W.γpos.le hp.2 hl
  have hu : worst (lessonProfile W P) ≤ 2^46 * linear W :=
    (worst_le _).mpr fun x _ => h5 x
  have h : worst (lessonProfile W P) ≤ 2^48 * nonlinear W := by
    linarith only [hu,dominates W ha]
  refine ⟨B,P,h1,h2,h3,h4,h,?_⟩
  intro f b T
  have ht : nonlinear W / 2^15 ≤ worst f := T.appendix_J37 hm he hp.1
  linarith only [ht,h]

theorem power_against_infima (S : Classes (Fin R)) (hs : W.Presented S)
    (hn : S.linear.Nonempty) :
    ∃ P : Lesson (Fin R) W.p W.δ, P.Reliable ∧ P.Capped (hardCap R W.L) ∧
      worst (lessonProfile W P) ≤ 2^63 * S.ad ∧
      worst (lessonProfile W P) ≤ 2^63 * S.pre := by
  obtain ⟨_,P,_,_,h1,h2,h3,_⟩ := power_against_every.{_,0,0} W hm he hp hl ha
  have hh (f) (hf : f ∈ S.ongoing) : nonlinear W / 2^15 ≤ worst f := by
    obtain ⟨T⟩ := hs.ongoing f hf
    exact T.appendix_J37 hm he hp.1
  have h4 : nonlinear W / 2^15 ≤ S.ad :=
    lower (hn.mono (S.linear_initial.trans S.initial_ongoing)) hh
  have h5 := (S.equation_22 hh hn).1
  exact ⟨P,h1,h2,by linarith only [h3,h4],by linarith only [h3,h4,h5]⟩

end
end PaperMath.Design
