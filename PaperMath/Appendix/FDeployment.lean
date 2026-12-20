module

public import PaperMath.Common.LiteralLaw
public import PaperMath.Common.NoLessonFees

/-! N.9 and the two deployment baselines of F.2. All infima use
the same experiment and both deterministic price units. -/
@[expose] public section
namespace PaperMath.Calibration.Reveal
noncomputable section
open Fees FixedLesson LinearStageExecution
open scoped Classical
variable {m r : ℕ} {γ : ℝ} (B : BCH.Setup m r γ) (hr : 64 ≤ r)
  (P : Mask m r (h r))
local instance missingEq : DecidableEq (Literal.Missing m r) := Classical.decEq _

include B hr in
theorem counts :
    (N m r:ℝ) ≤ 3 * ((m:ℝ) * h r) ∧ ((m:ℝ) * h r) + target m r = N m r ∧
    (r:ℝ) * target m r ≤ 2 * (N m r:ℝ) * s r ∧
    (N m r:ℝ) * s r ≤ (r:ℝ) * target m r := by
  obtain ⟨hs,hh,he⟩ := half hr
  have hh' := Nat.mul_le_mul_left m hh
  rw [mul_left_comm] at hh'
  have hm := B.blocks
  have hw : 1 ≤ m * h r := Nat.mul_pos hm (by omega)
  have hle : h r ≤ r := Nat.sub_le _ _
  have ht : (m:ℝ)*h r + (1 + (m:ℝ)*s r) = N m r := by
    exact_mod_cast (show m*h r + (1+m*s r) = N m r by
      rw [N,add_left_comm,← Nat.mul_add,show h r + s r = r by omega])
  have hu : (1:ℝ) ≤ (m:ℝ)*s r := by exact_mod_cast Nat.mul_pos hm (ceil_bounds B.pos).1
  have hr' : (s r:ℝ) ≤ r := by exact_mod_cast (show s r ≤ r by omega)
  have hl : (N m r:ℝ) = 1 + (m:ℝ)*r := by simp [N]
  refine ⟨by exact_mod_cast (show N m r ≤ 3*(m*h r) by unfold N; omega),ht,?_,?_⟩
  · rw [target,hl]
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg r),Nat.cast_nonneg
      (α := ℝ) (s r)]
  · rw [target,hl]
    linarith only [hr']

namespace Literal

def profile : Profile (Pos m r) := fun x _ => ∑ z, law B P x z * bill B P x z

include hr in
theorem fee :
    γ * N m r / 3 ≤ worst (profile B P) ∧ worst (profile B P) ≤ 400 * γ * N m r := by
  obtain ⟨hl,he,_⟩ := counts B hr
  constructor
  · apply le_trans _ (le_worst _ 0 false)
    have hz := (prob B P 0).2
    have h := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
      mul_le_mul_of_nonneg_left (per_path B P 0 hr z).1 ((prob B P 0).1 z)
    rw [← Finset.sum_mul,hz,one_mul] at h
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hl B.positive.le]) h
  · apply (worst_le _).mpr
    intro x b
    have hz := (prob B P x).2
    have h := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
      mul_le_mul_of_nonneg_left (per_path B P x hr z).2 ((prob B P x).1 z)
    rw [← Finset.sum_mul,hz,one_mul] at h
    apply le_trans h
    have ht : 0 ≤ γ*((m:ℝ)*Reveal.h r) := mul_nonneg B.positive.le (by positivity)
    linarith only [ht,congrArg (fun v => γ*v) he]

end Literal

include hr in
theorem appendix_N9 (D : (work B P).Lifts) :
    let W := work B P
    ∃ T : W.Scheme (W.checkFamily D), T.Votes 0 ∧ W.Performance T (2 * target m r) ∧
      ∀ S : Classes (Pos m r), W.Presented S → W.schemeProfile T ∈ S.linear →
        small * γ * target m r ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
          S.lin ≤ 2 * constant * γ * target m r := by
  let W := work B P
  obtain ⟨T,hv,hp,_⟩ := lesson.{0,0} B hr P D
  refine ⟨T,hv,hp,?_⟩
  intro S hs ht
  have hl (f) (hf : f ∈ S.ongoing) : small * γ * target m r ≤ worst f := by
    obtain ⟨Z⟩ := hs.ongoing f hf
    exact lower B hr P f _ Z
  have hne : S.linear.Nonempty := ⟨_,ht⟩
  obtain ⟨h1,h2⟩ := S.equation_22 hl hne
  have hu : worst (W.schemeProfile T) ≤ constant * γ * (2 * target m r) :=
    Workflow.Performance.worst_le W hp
  exact ⟨Fees.lower (hne.mono (S.linear_initial.trans S.initial_ongoing)) hl,h1,h2,
    (Fees.upper (fun f hf => hl f (S.initial_ongoing (S.linear_initial hf))) ht).trans
      (hu.trans (by linarith))⟩

end
end PaperMath.Calibration.Reveal
