module

public import PaperMath.Appendix.B6Lower

/-! Proposition B.4, equation (B.34), final PDF p. 29. The two branches of
the confidence hypothesis have common comparison constant 2^17. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E m} (C : X.Ledger) {w γ K δ : ℝ}

theorem appendix_B4 (hr : ∀ j, 1 ≤ stageWidth X.stage j) (hR : 16 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (hd : 0 < δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hregime : D2.Regime X.M X.stage δ) :
    γ * workflowPhi X.M X.stage ≤ 2^17 * K := by
  rcases hregime with ⟨hb,hL⟩ | ⟨hL,hΦ⟩
  · have h := C.appendix_B6_lower hr hb hR hw hg hK hd hprice hrisk hL
    linarith only [h,mul_le_mul_of_nonneg_left (workflowPhi_le_card X.M X.stage) hg.le]
  · have h := C.appendix_B3 hr hR hw hg hK hd hprice hrisk (max_le_iff.mp hL).1 hΦ
    have hp := (Nat.cast_nonneg m (α := ℝ)).trans (blocks_le_phi X.M X.stage hr)
    linarith only [h,mul_nonneg hg.le hp]

end
end PaperMath.Observation.Experiment.Ledger
