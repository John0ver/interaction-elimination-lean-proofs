module

public import PaperMath.Common.BridgeProduct
public import PaperMath.Common.BridgeLimitedCorrection
public import PaperMath.Common.BridgeTable

/-! All-confidence complete knowledge and the explicit power row estimates with actual pathwise bounds, including the nonlinear witness. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction FixedLesson Design
variable {R : ℕ} {ρ : Type*}

namespace Full
variable (W : Workflow (Fin R) ρ 1)

theorem capped_witnesses (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    (∃ f ∈ (Limited.family W (hardCap R W.L)).initial, ∀ x b, f x b ≤ 2^46 * nonlinear W) ∧
    (∃ g ∈ (Limited.family W (hardCap R W.L)).linear, ∀ x b, g x b ≤ 2^46 * linear W) := by
  have hr : 16 ≤ R := by simpa using W.large
  have hf : 0 ≤ fullF R := (Acquisition.F_pos (R := R) (by omega)).le
  have hfg : fullF R ≤ G R := geometricF_le_geometricG _
  have hg := hf.trans hfg
  have ha := (acq_floor R (Acquisition.log_eight W.δpos he)).1
  by_cases hc : Low R W.δ
  · obtain ⟨P,hP,hc',hu⟩ :=
      appendix_J2 hr W.noise W.δpos he W.wpos.le W.γpos.le hp.2 hc
    have hh := Limited.correction W P (by rw [hm]; exact le_top) hP
      (hardCap_nonneg hr (Acquisition.log_eight W.δpos he)) hc'
    refine ⟨⟨_,(Limited.family W (hardCap R W.L)).linear_initial hh,?_⟩,⟨_,hh,?_⟩⟩
    · intro x _
      unfold nonlinear
      linarith only [hu x,mul_nonneg W.γpos.le hf]
    · intro x _
      unfold linear
      linarith only [hu x,mul_nonneg W.γpos.le hg]
  · obtain ⟨_,hl,hraw⟩ := high hr W.δpos he hc
    obtain ⟨⟨ht,hf',ha'⟩,ht',hacc,_⟩ := raw_control W hm hp hl
    have hpsi : W.psi ≤ G R + raw R W.L := by
      rw [Workflow.psi,OneBlock.psi,hm]
      exact le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by simp)))
          ((Real.log_nonneg (by simp : (1:ℝ) ≤ (R:ℝ)+1)).trans hl))
    have hLp : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (R:ℝ)+1)).trans hl
    have hh : proposal W ≤ 16 * W.L * (G R + raw R W.L) :=
      ha'.trans (mul_le_mul_of_nonneg_left (add_le_add hfg le_rfl) (by positivity))
    obtain ⟨f,hf0,hf1⟩ := Limited.initial_upper W hacc.1 hp.2 ht hf' ha'
    obtain ⟨g,hg0,hg1⟩ := Limited.linear_upper W hacc.1 hp.2 ht' hpsi hh
    have hb : allowance W ≤ hardCap R W.L := by
      simpa only [Fintype.card_fin] using Limited.product_bound W hacc.1
    obtain ⟨hi,hk⟩ := Limited.mono W hb
    exact ⟨⟨f,hi hf0,fun x b => (hf1 x b).trans (scale hf ha W.γpos.le hraw ht)⟩,
      ⟨g,hk hg0,fun x b => (hg1 x b).trans (scale hg ha W.γpos.le hraw ht')⟩⟩

theorem capped_power (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (hl : Real.log R ≤ W.L) (ha : residualScale R ≤ acquisition R W.L) :
    let S := classes W
    ∃ (B : PowerRows R (radius R (precision W.δ))) (P : Correction.Lesson (Fin R) W.p W.δ),
      P.bits = B.h ∧ HEq P.H B.H ∧ P.Reliable ∧ P.Capped (hardCap R W.L) ∧
      lessonProfile W P ∈ (Limited.family W (hardCap R W.L)).linear ∧ worst (lessonProfile W P) ≤ 2^63 * S.ad ∧
      worst (lessonProfile W P) ≤ 2^63 * S.pre := by
  obtain ⟨B,P,h1,h2,h3,h4,h5,_⟩ := power_against_every.{_,0,0} W hm he hp hl ha
  have hmem : lessonProfile W P ∈ (Limited.family W (hardCap R W.L)).linear :=
    Limited.correction W P (by rw [hm]; exact le_top) h3
      (hardCap_nonneg (by simpa using W.large) (Acquisition.log_eight W.δpos he)) h4
  obtain ⟨⟨hu,hp',_⟩,_,_⟩ := Full.theorem_41 W hm he hp
  exact ⟨B,P,h1,h2,h3,h4,hmem,by linarith only [h5,hu],by linarith only [h5,hu,hp']⟩

end Full

end
end PaperMath.Bridge
