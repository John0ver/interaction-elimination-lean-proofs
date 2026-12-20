module

public import PaperMath.Appendix.B3

/-! Proposition B.7 (final PDF p. 35). No expert tape is selected.
The additional nullity term only strengthens the confidence hypothesis. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}

def nullityConfidence (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (δ : ℝ) : Prop :=
  max (Real.log ((Fintype.card ι:ℝ)+1))
    (((Fintype.card ι - M.rank : ℕ) : ℝ) + workflowPhi M stage + 8) ≤ Real.log (1/δ)

theorem nullity_sufficient {M : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {δ : ℝ}
    (h : nullityConfidence M stage δ) :
    Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ) ∧
    workflowPhi M stage ≤ Real.log (1/δ) + 2 * workflowTker M stage := by
  obtain ⟨hl,hΦ⟩ := max_le_iff.mp h
  exact ⟨hl, by linarith [workflowTker_nonneg M stage,
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι - M.rank))]⟩

theorem nullity_regime {M : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {δ : ℝ}
    (h : nullityConfidence M stage δ)
    (hp : RankSums.P (stageWidth stage) / workflowPhi M stage ≤ Real.log (1/δ)) :
    D2.Regime M stage δ := by
  obtain ⟨hl,hΦ⟩ := nullity_sufficient h
  have hL : 0 ≤ Real.log (1/δ) :=
    (Real.log_nonneg (by simp : (1:ℝ) ≤ Fintype.card ι + 1)).trans hl
  refine Or.inr ⟨max_le hl ?_,hΦ⟩
  rw [show RankSums.P (stageWidth stage) / (16 * workflowPhi M stage) =
    (RankSums.P (stageWidth stage) / workflowPhi M stage) / 16 by
      simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  linarith

namespace Experiment.Ledger
variable [MeasurableSpace A] [MeasurableSpace E] {X : Experiment ι ρ A E m} (C : X.Ledger)
  {w γ K δ : ℝ}

theorem appendix_B7 (hr : ∀ j, 1 ≤ stageWidth X.stage j) (hR : 16 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (hd : 0 < δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hL : nullityConfidence X.M X.stage δ) :
    γ * workflowPhi X.M X.stage / 2^14 ≤ K :=
  C.appendix_B3 hr hR hw hg hK hd hprice hrisk (nullity_sufficient hL).1 (nullity_sufficient hL).2

/-- The acquisition estimate under B.60 and L ≥ P/Φ, without adding
the upper side of the price window as a hypothesis. At the actual prices
the fee is bounded by the same constant times max(γ,wL/2) Φ. -/
theorem appendix_B7_acquisition (hr : ∀ j, 1 ≤ stageWidth X.stage j)
    (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hd : 0 < δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hL : nullityConfidence X.M X.stage δ)
    (hp : RankSums.P (stageWidth X.stage) / workflowPhi X.M X.stage ≤ Real.log (1/δ)) :
    γ * workflowPhi X.M X.stage / 2^14 ≤ K ∧
    ∃ P : D2.InitialProcedure X.M X.stage δ w (max γ (w * Real.log (1/δ) / 2)),
      ∀ x, (∑ s, P.law x s *
        (γ * ((∑ j, P.bits j : ℕ) : ℝ) + w * (P.calls (P.encode (X.M.mulVec x)) s : ℝ))) ≤
        D2.feeConstant * max γ (w * Real.log (1/δ) / 2) * workflowPhi X.M X.stage := by
  let r := max γ (w * Real.log (1/δ) / 2)
  have hgr : γ ≤ r := le_max_left _ _
  have hpr : r/2 ≤ w * Real.log (1/δ) ∧ w * Real.log (1/δ) ≤ 2*r := by
    have h1 : w * Real.log (1/δ) / 2 ≤ r := le_max_right _ _
    have h2 : r ≤ 2 * (w * Real.log (1/δ)) := max_le (by linarith) (by linarith)
    constructor <;> linarith
  obtain ⟨P⟩ := (D2.appendix_D2 X.M X.stage hr hR X.p (fun i => ⟨X.low i,X.high i⟩)
    hd hw.le (hg.le.trans hgr) hpr (nullity_regime hL hp)).2
  refine ⟨C.appendix_B7 hr hR hw hg hK hd hprice hrisk hL, P, fun x => ?_⟩
  apply le_trans _ (P.expected_fee x)
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right hgr (Nat.cast_nonneg _)) _) (P.law_nonneg x s)

end Experiment.Ledger
end
end PaperMath.Observation
