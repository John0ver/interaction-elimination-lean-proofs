module

public import PaperMath.Common.BridgePrice
public import PaperMath.Common.BridgeNoLesson
public import PaperMath.Common.BridgeMain

/-! The geometric formulas for every fixed positive price interval. This result uses the actual access classes for both prices. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Fees.PriceWindow
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Price
variable (W : Workflow ι ρ m) {a b : ℝ}

theorem nonempty (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) (k : Kind) :
    (stock W k).Nonempty := by
  have he : W.δ ≤ 1/8 :=
    (Observation.small_risk W.δpos (Observation.log_seventeen_le W.large hl)).trans (by norm_num)
  obtain ⟨h1,h2,h3⟩ := available W he
  have hn : (menu W k).Nonempty := by
    cases k
    · exact h3
    · exact h2
    · exact h1
  rw [image] at hn
  obtain ⟨_,c,hc,_⟩ := hn
  exact ⟨c,hc⟩

theorem window (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) (ha : 0 < a) (hb : a ≤ b)
    (hw : a ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ b) :
    ∃ V : Workflow ι ρ m, V.M = W.M ∧ V.stage = W.stage ∧ V.p = W.p ∧ V.δ = W.δ ∧
      V.γ = W.γ ∧ V.w = reference W.γ W.L ∧ V.Matched ∧
      ∀ k : Kind, min 1 a * optimum (menu V k) ≤ optimum (menu W k) ∧
        optimum (menu W k) ≤ max 1 (2*b) * optimum (menu V k) := by
  have h := Workflow.prices_compare hl ha hb hw (nonempty W hl .ongoing)
  let V := change W _ h.1.1
  refine ⟨V,rfl,rfl,rfl,rfl,rfl,rfl,⟨h.1.2.1,h.1.2.2.trans (by
    change W.γ ≤ 2 * W.γ
    linarith [W.γpos])⟩,?_⟩
  intro k
  rw [image,image,show stock V k = stock W k from unchanged W h.1.1 k]
  exact (Workflow.prices_compare hl ha hb hw (nonempty W hl k)).2

theorem geometric (hr : W.Regime) (ha : 0 < a) (hb : a ≤ b)
    (hw : a ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ b) :
    let S := classes W
    (min 1 a * (small * W.γ * W.phi) ≤ S.ad ∧ S.ad ≤ S.pre ∧
      S.pre ≤ max 1 (2*b) * (D2.feeConstant * W.γ * W.phi)) ∧
    (min 1 a * (small * W.γ * W.psi) ≤ S.lin ∧
      S.lin ≤ max 1 (2*b) * (D2.feeConstant * W.γ * W.psi)) ∧ S.pre ≤ S.lin := by
  have hl := Observation.regime_log_bound hr
  obtain ⟨V,hm,hs,_,hd,hg,_,hp,h⟩ := window W hl ha hb hw
  have hr' : V.Regime := by unfold Workflow.Regime; rw [hm,hs,hd]; exact hr
  obtain ⟨⟨lo,_,up⟩,⟨lo',up'⟩,_⟩ := theorem_31 V hp hr'
  have hf : V.phi = W.phi := by unfold Workflow.phi; rw [hm,hs]
  have ht : V.psi = W.psi := by unfold Workflow.psi; rw [hm,hs]
  rw [hg,hf] at lo up
  rw [hg,ht] at lo' up'
  have hn := le_min (by norm_num : (0:ℝ) ≤ 1) ha.le
  have hu : 0 ≤ max 1 (2*b) := zero_le_one.trans (le_max_left _ _)
  have he : W.δ ≤ 1/8 :=
    (Observation.small_risk W.δpos (Observation.log_seventeen_le W.large hl)).trans (by norm_num)
  obtain ⟨hi,hj⟩ := (classes W).equation_22 (a := 0) (by
    rintro g ⟨P⟩
    rw [← Workflow.prices_exact P.view]
    exact total_nonneg W.γpos W.wpos _) (available W he).1
  exact ⟨⟨(mul_le_mul_of_nonneg_left lo hn).trans (h .ongoing).1,hi,
    (h .initial).2.trans (mul_le_mul_of_nonneg_left up hu)⟩,
    ⟨(mul_le_mul_of_nonneg_left lo' hn).trans (h .linear).1,
      (h .linear).2.trans (mul_le_mul_of_nonneg_left up' hu)⟩,hj⟩

end Price

end
end PaperMath.Bridge
