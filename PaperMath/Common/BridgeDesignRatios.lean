module

public import PaperMath.Common.BridgeDesign

/-! N.1. Ratios, an attained initial upper witness, and the conditional divergence comparison on the original protocol classes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Design
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

theorem ratios_N1 (W : Workflow ι ρ m) (hp : W.Matched) (hr : W.Regime) :
    let S := classes W
    1 ≤ factor ∧ 0 < S.ad ∧ 0 < S.pre ∧ 0 < S.lin ∧
    (1 ≤ S.pre/S.ad ∧ S.pre/S.ad ≤ factor) ∧
    (1/factor * (S.lin/S.ad) ≤ S.lin/S.pre ∧ S.lin/S.pre ≤ S.lin/S.ad) := by
  let D := Design.actual W hp hr
  obtain ⟨h1,h2,h3⟩ := Design.positive D
  exact ⟨factor_ge,h1,h2,h3,Design.ratios D⟩

/-- One actual initial protocol realizes the comparison. In particular,
the optimal initial fee need not be attained. -/
theorem initial_N1 (W : Workflow ι ρ m) (hp : W.Matched) (hr : W.Regime) :
    ∃ f ∈ (classes W).initial, (classes W).pre ≤ worst f ∧
      worst f ≤ factor * (classes W).ad ∧
      1/factor * ((classes W).lin/(classes W).ad) ≤ (classes W).lin/worst f := by
  obtain ⟨f,hf,h⟩ := (witnesses W hp hr).1
  have hv := (worst_le _).mpr h
  have hl := (theorem_31 W hp hr).1.1
  rw [mul_assoc] at hv hl
  have hu := Design.compare hv hl
  have hf' : (classes W).pre ≤ worst f := by
    apply Fees.upper (a := small * W.γ * W.phi) _ hf
    intro g hg
    obtain ⟨D⟩ := (presented W).ongoing g ((classes W).initial_ongoing hg)
    exact D.lower hp.1 hr
  obtain ⟨_,ha,hb,hc,_⟩ := ratios_N1 W hp hr
  refine ⟨f,hf,hf',hu,?_⟩
  apply le_trans _ (div_le_div_of_nonneg_left hc.le (hb.trans_le hf') hu)
  have hk := factor_pos
  exact le_of_eq (by field_simp)

open Filter in
theorem growing_N1 {I R : ℕ → Type*} [∀ n, Fintype (I n)] {b : ℕ → ℕ}
    (W : ∀ n, Workflow (I n) (R n) (b n)) (hp : ∀ n, (W n).Matched)
    (hr : ∀ n, (W n).Regime) :
    Tendsto (fun n => (classes (W n)).lin/(classes (W n)).ad) atTop atTop ↔
      Tendsto (fun n => (classes (W n)).lin/(classes (W n)).pre) atTop atTop := by
  constructor
  · exact Design.growing (fun n => Design.actual (W n) (hp n) (hr n))
  · exact tendsto_atTop_mono (fun n => (Design.ratios (Design.actual (W n) (hp n) (hr n))).2.2)

end
end PaperMath.Bridge
