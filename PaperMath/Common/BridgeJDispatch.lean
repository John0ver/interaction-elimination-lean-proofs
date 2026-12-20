module

public import PaperMath.Common.BridgeJPower
public import PaperMath.Common.BridgeJIngredients

/-! J.42–J.43 including the full logarithmic range of the fixed linear comparison. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction Observation BCH FixedLesson Design
variable {R t h : ℕ} {ρ : Type*}

namespace Full

variable (W : Workflow (Fin R) ρ 1)

/-- The comparison in the last paragraph of the proof of Theorem 4.1
is against the infimum for the linear class. -/
theorem power_linear_comparison (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8)
    (hp : W.Matched) (hl : Real.log R ≤ W.L) :
    let t := radius R (precision W.δ)
    let T := Limited.family W (hardCap R W.L)
    let S := classes W
    ∃ (B : PowerRows R t) (P : Correction.Lesson (Fin R) W.p W.δ),
      P.bits = B.h ∧ HEq P.H B.H ∧ P.radius = t ∧ P.Reliable ∧
      lessonProfile W P ∈ T.linear ∧
      S.lin ≤ T.lin ∧ T.lin ≤ worst (lessonProfile W P) ∧
      worst (lessonProfile W P) ≤ 2^59 * S.lin ∧
      ∀ g ∈ S.linear, worst (lessonProfile W P) ≤ 2^59 * worst g := by
  intro t T S
  obtain ⟨B,P,_,_,_,hb,hH,ht,hr,_,hp',hi,hj,hu⟩ := appendix_J29_actual W hm he hp.2 hl
  have hmem : lessonProfile W P ∈ S.linear :=
    (Limited.forget W (hardCap R W.L)).2.2 hp'
  have hlo : ∀ g ∈ S.linear, W.γ * (G R + acquisition R W.L) / 2^13 ≤ worst g := by
    intro g hg
    obtain ⟨D⟩ := (presented W).linear _ hg
    exact D.appendix_J42 hm he hp.1
  have hlin : W.γ * (G R + acquisition R W.L) / 2^13 ≤ S.lin :=
    Fees.lower ⟨_,hmem⟩ hlo
  exact ⟨B,P,hb,hH,ht,hr,hp',hi,hj,by linarith only [hu,hlin],
    fun g hg => by linarith only [hu,hlo g hg]⟩

/-- Both caps and both actual fee infima on the high branch of J.43. -/
theorem high_comparison (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8)
    (hp : W.w * W.L ≤ 2*W.γ) (hq : 4*R < precision W.δ ^ 2) :
    let S := classes W
    let T := Limited.family W (hardCap R W.L)
    Real.sqrt R < W.L ∧ Real.log ((R:ℝ)+1) ≤ W.L ∧ raw R W.L ≤ 2*acquisition R W.L ∧
    (S.pre ≤ T.pre ∧ T.pre ≤ 2^46 * nonlinear W) ∧
    (S.lin ≤ T.lin ∧ T.lin ≤ 2^46 * linear W) := by
  intro S T
  have hr : 16 ≤ R := by simpa using W.large
  have hl : Real.sqrt R < W.L := by
    have hq' : (4:ℝ)*R < (precision W.δ:ℝ)^2 := by exact_mod_cast hq
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R)
    have h : 2*Real.sqrt R < precision W.δ := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (precision W.δ), Real.sqrt_nonneg (R:ℝ)]
    have hδ : 2 ≤ W.L := Acquisition.log_eight W.δpos he
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hnn : 0 ≤ Real.logb 2 (1/W.δ) := by
      rw [Real.logb]
      exact div_nonneg (show 0 ≤ W.L by linarith) h2.le
    have ht : (precision W.δ-1:ℝ)*Real.log 2 < W.L := by
      rw [← lt_div_iff₀ h2,precision,Workflow.L,← Real.logb]
      linarith [Nat.ceil_lt_add_one hnn]
    exact lt_of_le_of_lt (show Real.sqrt R ≤ (2*Real.sqrt R-1)*Real.log 2 by
      nlinarith [sqrt_width hr,two_thirds_lt_log_two])
      ((mul_lt_mul_of_pos_right (by linarith) h2).trans ht)
  have h₁ := (log_sqrt hr).trans hl.le
  have h₂ := appendix_J25 hr hl.le
  obtain ⟨⟨hi,hi'⟩,⟨hk,hk'⟩⟩ := appendix_J24_actual W hm hp h₁
  obtain ⟨hf,hg,_⟩ := appendix_J1_geometry hr
  have hx := (acq_floor R (Acquisition.log_eight W.δpos he)).1
  have hraw : 0 ≤ raw R W.L := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by simp))) ((Real.sqrt_nonneg _).trans hl.le)
  exact ⟨hl,h₁,h₂,⟨hi,hi'.trans (scale (zero_le_one.trans hf) hx W.γpos.le h₂
      (hf.trans (le_add_of_nonneg_right hraw)))⟩,
    hk,hk'.trans (scale (zero_le_one.trans (hf.trans hg)) hx W.γpos.le h₂
      ((hf.trans hg).trans (le_add_of_nonneg_right hraw)))⟩

end Full

end
end PaperMath.Bridge
