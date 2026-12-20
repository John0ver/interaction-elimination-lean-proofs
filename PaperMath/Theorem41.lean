module

public import PaperMath.Common.CompleteDispatch
public import PaperMath.Common.CompletePowerFee

/-! Theorem 4.1, single-block complete expertise. We give explicit
protocol-wise bounds, the integer dispatch to both witnesses and the
transfer to infima with the presentation and witness membership
requirements stated separately. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open Fees FixedLesson Correction JIsolation
open scoped Classical
variable {R : ℕ} {ρ : Type*} (W : Workflow (Fin R) ρ 1)

def lessonProfile (P : Lesson (Fin R) W.p W.δ) : Profile (Fin R) :=
  fun x _ => P.fee W.w W.γ x

def nonlinear := W.γ * (fullF R + acquisition R W.L)
def linear := W.γ * (G R + acquisition R W.L)

inductive Built (W : Workflow (Fin R) ρ 1) : Profile (Fin R) → Profile (Fin R) → Prop
  | low (hc : Low R W.δ) (P : Lesson (Fin R) W.p W.δ)
      (hr : P.Reliable) (hb : P.Capped (hardCap R W.L))
      (hf : P.Bounded W.w W.γ (2^46 * (W.γ * acquisition R W.L))) :
      Built W (lessonProfile W P) (lessonProfile W P)
  | high (hc : ¬ Low R W.δ) (P : Cover W) (Q : Subspaces W)
      (h : RawPerformance W P Q) : Built W (profile W P) (W.schemeProfile Q)

theorem dispatch (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    ∃ f g, Built W f g := by
  have hr : 16 ≤ R := by simpa using W.large
  by_cases hc : Low R W.δ
  · obtain ⟨P,hP,hcap,hfee⟩ :=
      appendix_J2 hr W.noise W.δpos he W.wpos.le W.γpos.le hp.2 hc
    exact ⟨_,_,.low hc P hP hcap hfee⟩
  · obtain ⟨P,Q,h⟩ := appendix_J24 W hm hp (high hr W.δpos he hc).2.1
    exact ⟨_,_,.high hc P Q h⟩

theorem high_fee {a r b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ γ)
    (hr : r ≤ 2 * b) :
    constant * γ * (a+r) ≤ 2^46 * (γ*(a+b)) := by
  have h : a+r ≤ 2*(a+b) := by linarith
  have ht : 2 * constant ≤ (2:ℝ)^46 := by norm_num [constant]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg constant_pos.le hg),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hg (add_nonneg ha hb))]

theorem upper (he : W.δ ≤ 1/8) {f g} (h : Built W f g) :
    worst f ≤ 2^46 * nonlinear W ∧ worst g ≤ 2^46 * linear W := by
  have hr : 16 ≤ R := by simpa using W.large
  have hf : 0 ≤ fullF R := (Acquisition.F_pos (R := R) (by omega)).le
  have hg : 0 ≤ G R := hf.trans (geometricF_le_geometricG _)
  have ha := (acq_floor R (Acquisition.log_eight W.δpos he)).1
  cases h with
  | low hc P hrel hb hfee =>
    have h0 : worst (lessonProfile W P) ≤ 2^46 * (W.γ * acquisition R W.L) :=
      (worst_le _).mpr (fun x _ => hfee x)
    unfold nonlinear linear
    exact ⟨by linarith only [h0,mul_nonneg W.γpos.le hf],
      by linarith only [h0,mul_nonneg W.γpos.le hg]⟩
  | high hc P Q h =>
    have ht := (high hr W.δpos he hc).2.2
    exact ⟨h.fee.trans (high_fee hf ha W.γpos.le ht),
      (Workflow.Performance.worst_le W h.linear).trans (high_fee hg ha W.γpos.le ht)⟩

theorem protocol_comparison (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    (∀ f b, W.Presentation f b → nonlinear W / 2^15 ≤ worst f) ∧
    (∀ g b, W.LinearPresentation g b → linear W / 2^13 ≤ worst g) ∧
    ∃ f g, Built W f g ∧ worst f ≤ 2^46 * nonlinear W ∧ worst g ≤ 2^46 * linear W := by
  obtain ⟨f,g,h⟩ := dispatch W hm he hp
  exact ⟨fun _ _ Z => Z.appendix_J37 hm he hp.1,fun _ _ T => T.appendix_J42 hm he hp.1,
    f,g,h,upper W he h⟩

theorem theorem_41 (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (S : Classes (Fin R)) (hs : W.Presented S)
    {f g} (hb : Built W f g) (hf : f ∈ S.initial) (hg : g ∈ S.linear) :
    (nonlinear W / 2^15 ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ 2^46 * nonlinear W) ∧
    (linear W / 2^13 ≤ S.lin ∧ S.lin ≤ 2^46 * linear W) ∧ S.pre ≤ S.lin := by
  obtain ⟨h1,h2⟩ := upper W he hb
  apply S.compare _ _ hf hg ((worst_le _).mp h1) ((worst_le _).mp h2)
  · intro a h
    obtain ⟨Z⟩ := hs.ongoing a h
    exact Z.appendix_J37 hm he hp.1
  · intro a h
    obtain ⟨T⟩ := hs.linear a h
    exact T.appendix_J42 hm he hp.1

theorem power_comparison (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (hl : Real.log R ≤ W.L) :
    ∃ (B : PowerRows R (radius R (precision W.δ))) (P : Lesson (Fin R) W.p W.δ),
      P.bits = B.h ∧ HEq P.H B.H ∧ P.Reliable ∧ P.Capped (hardCap R W.L) ∧
      worst (lessonProfile W P) ≤ 2^46 * linear W ∧
      ∀ f b, W.LinearPresentation f b → worst (lessonProfile W P) ≤ 2^59 * worst f := by
  have hr : 16 ≤ R := by simpa using W.large
  obtain ⟨B,P,h1,h2,_,h3,h4,h5⟩ :=
    appendix_J29 hr W.noise W.δpos he W.wpos.le W.γpos.le hp.2 hl
  have hu : worst (lessonProfile W P) ≤ 2^46 * linear W :=
    (worst_le _).mpr fun x _ => h5 x
  refine ⟨B,P,h1,h2,h3,h4,hu,?_⟩
  intro f b T
  have h : linear W / 2^13 ≤ worst f := T.appendix_J42 hm he hp.1
  linarith only [h,hu]

theorem constant_confidence (R : ℕ) {L : ℝ} (hL : 2 ≤ L) :
    (R:ℝ)/L ≤ acquisition R L ∧ acquisition R L ≤ R := by
  have hl : 0 < L := by linarith
  refine ⟨(acq_floor R hL).2,(div_le_iff₀ hl).mpr ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < L+1)]) (Nat.cast_nonneg _)

end
end PaperMath.Complete
