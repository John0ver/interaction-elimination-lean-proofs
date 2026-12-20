module

public import PaperMath.Common.InitialEncoding
public import PaperMath.Appendix.E1Upper

/-! Proposition E.1 (PDF pp. 41–42). The lower estimate uses the linear label
matrix in B.7 and E.2, with the actual charge for completed initial words.
The upper estimate gives a legal fixed matrix and its prescribed labels. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter LinearStageExecution
open scoped Classical
variable {ι ρ κ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E]

theorem regime_log_bound {M : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {δ : ℝ}
    (hr : D2.Regime M stage δ) :
    Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1/δ) := by
  rcases hr with ⟨_,hL⟩ | hgeo
  · have hn : 0 ≤ Real.log ((Fintype.card ι : ℝ) + 1) :=
      Real.log_nonneg (by simp)
    linarith
  · exact (le_max_left _ _).trans hgeo.1

/-- Average the per-world inequalities under the same uniform prior used
for the completed-word bound. -/
theorem add_uniform_lower {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    {a b γ K : ℝ} (hg : 0 ≤ γ) (ha : a ≤ (∑ x, f x) / Fintype.card Ω)
    (h : ∀ x, γ * f x + b ≤ K) : γ * a + b ≤ K := by
  have hn : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at hs
  have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp ha) hg
  apply le_of_mul_le_mul_right _ hn
  linarith only [hs,hm]

namespace Experiment.Ledger
variable {X : Experiment ι ρ A E m} (C : X.Ledger) (S : Matrix κ ι (ZMod 2))
  {w γ K δ : ℝ}

theorem appendix_E6 (hS : X.LabelBits S) (D : InitialEncoding C S)
    (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hd : 0 < δ)
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1/δ)) (hrisk : X.Reliable δ) :
    γ * ((S.rank : ℝ) / 2) + (w * Real.log (1/δ)) / (2 * Real.log 7) *
      workflowTker S X.stage ≤ K := by
  have h17 := log_seventeen_le hR hL
  have h8 : δ ≤ 1/8 := by linarith [small_risk hd h17]
  exact add_uniform_lower C.meanPaid hg.le (C.communication_lower S D hw hg hK h8 hrisk)
    (C.fee_with_communication S hS hw hg hK hd h17 hrisk)

theorem appendix_E1_lower [Fintype κ] (hrow : rowSpace S ≤ rowSpace X.M)
    (hS : X.LabelBits S) (D : InitialEncoding C S)
    (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hd : 0 < δ) (hprice : γ / 2 ≤ w * Real.log (1/δ))
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1/δ)) (hrisk : X.Reliable δ) :
    γ / 8 * workflowG X.M X.stage ≤ K := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have he : γ / 8 ≤ (w * Real.log (1/δ)) / (2 * Real.log 7) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hprice,mul_lt_mul_of_pos_left BSC.log_seven_lt_two hg]
  calc
    _ ≤ γ / 8 * ((S.rank : ℝ) + workflowTker S X.stage) :=
      mul_le_mul_of_nonneg_left (workflowG_le_rank_residual X.M S X.stage hrow) (by positivity)
    _ ≤ γ * ((S.rank : ℝ) / 2) + (w * Real.log (1/δ)) / (2 * Real.log 7) *
        workflowTker S X.stage := by
      rw [mul_add]
      exact add_le_add (by nlinarith [show (0:ℝ) ≤ (S.rank:ℝ) from Nat.cast_nonneg _])
        (mul_le_mul_of_nonneg_right he (workflowTker_nonneg S X.stage))
    _ ≤ K := C.appendix_E6 S hS D hR hw hg hK hd hL hrisk

/-- The two directions of (3.2) as a uniform bound for every finite
worst-case budget and a constructive witness of the upper bound. -/
theorem appendix_E1 [Fintype κ] (hrow : rowSpace S ≤ rowSpace X.M)
    (hS : X.LabelBits S) (D : InitialEncoding C S)
    (hr : ∀ j, 1 ≤ stageWidth X.stage j) (hR : 16 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hprice : γ / 2 ≤ w * Real.log (1/δ) ∧ w * Real.log (1/δ) ≤ 2 * γ)
    (hregime : D2.Regime X.M X.stage δ) (hrisk : X.Reliable δ) :
    γ / 8 * workflowG X.M X.stage ≤ K ∧ 0 < D2.feeConstant ∧
    Nonempty (E1Upper.FixedLinearProcedure X.M X.stage δ w γ) :=
  ⟨C.appendix_E1_lower S hrow hS D hR hw hg hK hd hprice.1 (regime_log_bound hregime) hrisk,
    E1Upper.appendix_E1_upper X.M X.stage hr hR X.p (fun i => ⟨X.low i, X.high i⟩)
      hd hw.le hg.le hprice hregime⟩

end Experiment.Ledger
end
end PaperMath.Observation
