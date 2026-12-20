module

public import PaperMath.Common.BridgeJRaw
public import PaperMath.Common.BridgeJCorrection
public import PaperMath.Common.CompletePowerFee

/-! J.26–J.29 at the given radius in the original model. The linear fee bound uses only the stated logarithmic threshold and upper price. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction Observation BCH FixedLesson Design
variable {R t h : ℕ} {ρ : Type*}

namespace Full

variable (W : Workflow (Fin R) ρ 1)

/-- The four summands just before J.29, before the absolute multiplier
on the observation terms in J.4. -/
theorem power_summands (he : W.δ ≤ 1/8) (hp : W.w * W.L ≤ 2*W.γ)
    (hl : Real.log R ≤ W.L) (B : PowerRows R (radius R (precision W.δ))) :
    let t := radius R (precision W.δ)
    let U := residualScale R
    W.γ * B.h ≤ W.γ * (R / W.L + 6 * U) ∧
    W.w * (R * W.L / ((2*t+1:ℕ):ℝ)) ≤ 4 * (W.γ * U) ∧
    W.w * (R * Real.log ((R:ℝ)/t)) ≤ 8 * (W.γ * acquisition R W.L) ∧
    W.w * ((W.L + Real.log R)/(R:ℝ)^2) ≤ 4*W.γ/(R:ℝ)^2 := by
  intro t U
  have hr : 16 ≤ R := by simpa using W.large
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  obtain ⟨hq,hq₁,hq₂⟩ := precision_spec W.δpos he
  obtain ⟨_,_,ha,hb⟩ := appendix_J27 hr hq
  have hd := (appendix_J28 hr hq hL hl hq₂).2.2
  have hdiv : (R:ℝ)/precision W.δ ≤ R/W.L :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hq₁.le
  have hh : (B.h:ℝ) ≤ (t:ℝ) * ell R := by exact_mod_cast B.length_le
  refine ⟨mul_le_mul_of_nonneg_left (hh.trans (ha.trans (add_le_add hdiv le_rfl))) W.γpos.le,
    ?_,?_,(power_fallback (by omega) W.wpos.le W.γpos.le hp hl).1⟩
  · apply (certificate_price (R := R) (appendix_J26 hr hq).1 hp W.γpos.le).trans
    unfold U
    linarith only [mul_le_mul_of_nonneg_left hb W.γpos.le]
  · have h := price_mul W.wpos.le hp hL (R := R) (by norm_num : (0:ℝ) ≤ 4)
      (show R * Real.log ((R:ℝ)/t) ≤ 4 * (R * Real.log (W.L+1)) by
        linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) R)])
    norm_num at h
    exact h

/-- The row system, distance, zero-word recovery and bound on every
truth pertain to one and the same matrix. The lower price assumption
and the condition U ≤ A are unnecessary here. -/
theorem appendix_J29_actual (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8)
    (hp : W.w * W.L ≤ 2*W.γ) (hl : Real.log R ≤ W.L) :
    let t := radius R (precision W.δ)
    let T := Limited.family W (hardCap R W.L)
    ∃ (B : PowerRows R t) (P : Correction.Lesson (Fin R) W.p W.δ),
      B.h ≤ t * ell R ∧ Separated B.H t ∧
      (∃ L : (Fin B.h → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2),
        (∀ d, B.H.mulVec (L d) = d) ∧
        ∀ d, decode B.H t d = PowerLocator.recover B.points t B.H L d 0) ∧
      P.bits = B.h ∧ HEq P.H B.H ∧ P.radius = t ∧ P.Reliable ∧
      P.Capped (sharp R t (R / ((2*t+1:ℕ):ℝ)) W.L) ∧
      lessonProfile W P ∈ T.linear ∧
      (classes W).lin ≤ T.lin ∧ T.lin ≤ worst (lessonProfile W P) ∧
      worst (lessonProfile W P) ≤ 2^46 * (W.γ * (G R + acquisition R W.L)) := by
  intro t T
  have hr : 16 ≤ R := by simpa using W.large
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  obtain ⟨hq,hq₁,hq₂⟩ := precision_spec W.δpos he
  obtain ⟨ht,hu⟩ := appendix_J26 hr hq
  obtain ⟨B⟩ := power_rows (R := R) (by omega) t
  obtain ⟨hcap,P,hb,hH,ht',hr',hc,hmem,hfee⟩ := lemma_J1 W hm B.rank B.separated ht
    (by simpa using hu) he
  rw [Fintype.card_fin] at hcap hc hmem
  have hmem' : lessonProfile W P ∈ T.linear := (Limited.mono W hcap).2 hmem
  have hi := (Limited.forget W (hardCap R W.L)).2.2
  have hn : ∀ f ∈ (classes W).linear, 0 ≤ worst f := fun f h =>
    worst_nonnegative W f ((classes W).initial_ongoing ((classes W).linear_initial h))
  refine ⟨B,P,B.length_le,B.separated,B.decoder,hb,hH,ht',hr',hc,hmem',
    inclusion hn ⟨_,hmem'⟩ hi,Fees.upper (fun f h => hn f (hi h)) hmem',?_⟩
  apply (worst_le _).mpr
  intro x _
  have hh := hfee x
  rw [Fintype.card_fin] at hh
  exact hh.trans (power_fee hr hq hL hl hq₁.le hq₂ B.length_le W.wpos.le W.γpos.le hp)

end Full

end
end PaperMath.Bridge
