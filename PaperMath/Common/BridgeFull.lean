module

public import PaperMath.Common.BridgeMain
public import PaperMath.Common.BridgeCorrection

/-! Theorem 4.1 on actual transcript fees. For short confidence parameters the same fixed correction lesson witnesses both upper estimates. For larger confidence use the two cell constructions. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete Correction JIsolation
variable {R : ℕ} {ρ : Type*}

namespace Full
variable (W : Workflow (Fin R) ρ 1)

theorem scale {a r b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ γ)
    (hr : r ≤ 2 * b) (ht : 1 ≤ a+r) :
    D2.feeConstant * γ * (a+r) ≤ 2^46 * (γ*(a+b)) := by
  have hc : D2.feeConstant ≤ FixedLesson.constant := by norm_num [D2.feeConstant,FixedLesson.constant]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hg)
    (zero_le_one.trans ht)).trans (Complete.high_fee ha hb hg hr)

theorem witnesses (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    (∃ f ∈ (classes W).initial, ∀ x b, f x b ≤ 2^46 * nonlinear W) ∧
    (∃ g ∈ (classes W).linear, ∀ x b, g x b ≤ 2^46 * linear W) := by
  have hr : 16 ≤ R := by simpa using W.large
  have hf : 0 ≤ fullF R := (Acquisition.F_pos (R := R) (by omega)).le
  have hfg : fullF R ≤ G R := geometricF_le_geometricG _
  have hg := hf.trans hfg
  have ha := (acq_floor R (Acquisition.log_eight W.δpos he)).1
  by_cases hc : Low R W.δ
  · obtain ⟨P,hP,_,hu⟩ :=
      appendix_J2 hr W.noise W.δpos he W.wpos.le W.γpos.le hp.2 hc
    have hh := correction_member W P (by rw [hm]; exact le_top) hP
    refine ⟨⟨_,(classes W).linear_initial hh,?_⟩,⟨_,hh,?_⟩⟩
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
    obtain ⟨f,hf0,hf1⟩ := initial_upper W hacc.1 hp.2 ht hf' ha'
    obtain ⟨g,hg0,hg1⟩ := linear_upper W hacc.1 hp.2 ht' hpsi hh
    exact ⟨⟨f,hf0,fun x b => (hf1 x b).trans (scale hf ha W.γpos.le hraw ht)⟩,
      ⟨g,hg0,fun x b => (hg1 x b).trans (scale hg ha W.γpos.le hraw ht')⟩⟩

theorem theorem_41 (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    let S := classes W
    (nonlinear W / 2^15 ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ 2^46 * nonlinear W) ∧
    (linear W / 2^13 ≤ S.lin ∧ S.lin ≤ 2^46 * linear W) ∧ S.pre ≤ S.lin := by
  obtain ⟨⟨f,hf,hfu⟩,⟨g,hg,hgu⟩⟩ := witnesses W hm he hp
  apply (classes W).compare _ _ hf hg hfu hgu
  · intro f h
    obtain ⟨D⟩ := (presented W).ongoing _ h
    exact D.appendix_J37 hm he hp.1
  · intro g h
    obtain ⟨D⟩ := (presented W).linear _ h
    exact D.appendix_J42 hm he hp.1

end Full

end
end PaperMath.Bridge
