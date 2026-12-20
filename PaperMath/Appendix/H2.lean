module

public import PaperMath.Common.SoloCosts
public import PaperMath.Common.NoLessonFees
public import PaperMath.Common.AcquisitionRatio

/-! Proposition H.2. The lower bound is on the original ongoing
policy. The membership hypotheses for the infima describe how the
displayed solo simulation and the stopped majority are included. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open Observation BoundedBlock
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {b : Bool} {S : Classes ι}
universe a e

theorem Presentation.singleton_lower (Z : W.Presentation f b)
    (hM : W.M = 0) (hs : Function.Bijective W.stage) (he : W.δ ≤ 1/8) :
    7 * W.w * Fintype.card ι / (64 * Real.log 7) *
      Real.log (Fintype.card ι / W.δ) ≤ worst f :=
  Z.C.appendix_H12 W.large (Z.matrix_eq.trans hM) (by rw [Z.stage_eq]; exact hs)
    W.δpos he Z.reliable W.wpos W.γpos Z.budget

theorem appendix_H2 (hM : W.M = 0) (hs : Function.Bijective W.stage)
    (he : W.δ ≤ 1/8) (h : ContainsSolo.{a,e} W S)
    (hm : majorityProfile W.stage W.p W.δ W.w ∈ S.linear) :
    S.ad = S.pre ∧ S.pre = S.lin ∧
    7 * W.w * Fintype.card ι / (64 * Real.log 7) *
      Real.log (Fintype.card ι / W.δ) ≤ S.ad ∧
    S.lin ≤ 64 * W.w * Fintype.card ι * Real.log (Fintype.card ι / W.δ) := by
  have hn : S.ongoing.Nonempty := ⟨_,S.initial_ongoing (S.linear_initial hm)⟩
  obtain ⟨ha,hb⟩ := h.equal hM hn
  refine ⟨ha,hb,Fees.lower hn ?_,?_⟩
  · intro f hf
    obtain ⟨Z,_⟩ := h f hf
    exact (Z false).singleton_lower hM hs he
  · exact (Fees.upper (fun v hv => h.nonnegative v
      (S.initial_ongoing (S.linear_initial hv))) hm).trans (W.singleton_upper he).2.2.2

theorem singleton_scale (he : W.δ ≤ 1/8) (hp : W.Matched) :
    W.γ / 2 * (1 + Real.log (Fintype.card ι) / W.L) ≤
      W.w * Real.log (Fintype.card ι / W.δ) ∧
    W.w * Real.log (Fintype.card ι / W.δ) ≤
      2 * W.γ * (1 + Real.log (Fintype.card ι) / W.L) := by
  have hr : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 1 ≤ Fintype.card ι by
    have := W.large; omega)
  have hL : 0 < W.L := lt_of_lt_of_le (by norm_num) (Acquisition.log_eight W.δpos he)
  have ht : 0 ≤ 1 + Real.log (Fintype.card ι) / W.L :=
    add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hr) hL.le)
  have eq : Real.log (Fintype.card ι / W.δ) =
      W.L * (1 + Real.log (Fintype.card ι) / W.L) := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ hL.ne',L,Real.log_div
      (by linarith : (Fintype.card ι:ℝ) ≠ 0) W.δpos.ne',Real.log_div one_ne_zero W.δpos.ne',
      Real.log_one]
    ring
  rw [eq,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hp.1 ht,mul_le_mul_of_nonneg_right hp.2 ht⟩

theorem appendix_H13 (hM : W.M = 0) (hs : Function.Bijective W.stage)
    (he : W.δ ≤ 1/8) (hp : W.Matched) (h : ContainsSolo.{a,e} W S)
    (hm : majorityProfile W.stage W.p W.δ W.w ∈ S.linear) :
    7 / (128 * Real.log 7) * W.γ * Fintype.card ι *
      (1 + Real.log (Fintype.card ι) / W.L) ≤ S.ad ∧
    S.lin ≤ 128 * W.γ * Fintype.card ι * (1 + Real.log (Fintype.card ι) / W.L) := by
  obtain ⟨_,_,hl,hu⟩ := appendix_H2 hM hs he h hm
  obtain ⟨ha,hb⟩ := singleton_scale he hp
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  constructor
  · apply le_trans _ hl
    convert mul_le_mul_of_nonneg_left ha
      (by positivity : 0 ≤ 7 * Fintype.card ι / (64 * Real.log 7)) using 1 <;> ring
  · apply hu.trans
    convert mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ 64 * (Fintype.card ι:ℝ)) using 1 <;> ring

end
end PaperMath.Fees.Workflow
