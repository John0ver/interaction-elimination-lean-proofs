module

public import PaperMath.Common.SensorScore
public import PaperMath.Common.SensorPrice

/-! The bounded-width branch of N.1. The stage cost uses the true query count even though the final bound is stated for the coordinate budget. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}

open Observation.Experiment (stageCost score score_bounds)

section
namespace Experiment
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)

variable {L R w γ K δ : ℝ}

omit [Fintype ι] [Fintype I] in
theorem successful_score (hR : 0 < R) (L : ℝ) (u : BlockAnswer ι)
    (H : Public ι) (o : List (I × Bool)) :
    R - stageCost L H o ≤ R * score L R u (some (.chosen u H o)) := by
  rw [score]
  split_ifs with h
  · exact le_of_eq (by field_simp)
  · have h' : R < stageCost L H o := lt_of_not_ge (fun a => h ⟨rfl,a⟩)
    linarith

omit [Fintype ι] [Fintype I] in
theorem cost_vs_price (hL : 0 < L) (hg : 0 < γ) (hp : γ/2 ≤ w * L)
    (H : Public ι) (o : List (I × Bool)) :
    γ * stageCost L H o ≤ 8 * (γ * (paidLength H:ℝ) + w * o.length) := by
  have h : γ * (4/L) ≤ 8 * w := by
    rw [← mul_div_assoc,div_le_iff₀ hL]
    linarith
  unfold stageCost
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg o.length),
    mul_nonneg hg.le (Nat.cast_nonneg (paidLength H))]

namespace Ledger
variable {X} (C : X.Ledger)

theorem fee_nonneg_path (hw : 0 < w) (hg : 0 < γ) (x : ι → ZMod 2) (z : Sample A E I) :
    0 ≤ C.fee w γ x z := by unfold fee; positivity

theorem fee_score_ae (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hw : 0 < w) (hg : 0 < γ) (hp : γ/2 ≤ w * L) (x : ι → ZMod 2) :
    ∀ᵐ z ∂X.μ, γ * Fintype.card ι * (X.G x (m-1)).indicator (fun _ => (1:ℝ)) z -
        8 * C.fee w γ x z ≤ γ * Fintype.card ι * X.finalCredit L x z := by
  filter_upwards [C.records x] with z hz
  by_cases h : z ∈ X.G x (m-1)
  · obtain ⟨n,H,o,he,ht⟩ := X.P.successTrace_witness _ _ _ _ z h
    obtain ⟨ho,hb⟩ := (hz (m-1) le_rfl n H o he).2 rfl
    have hfee := C.bill_le hw.le γ x z
    rw [C.bill_eq,← hb,← ho] at hfee
    rw [Set.indicator_of_mem h,finalCredit,ht]
    have hs := mul_le_mul_of_nonneg_left (successful_score hr L (X.answer x (m-1)) H o) hg.le
    linarith only [hfee,hs,cost_vs_price hL hg hp H o]
  · rw [Set.indicator_of_notMem h,mul_zero]
    have hn : 0 ≤ X.finalCredit L x z := (score_bounds hL hr _ _).1
    exact le_trans (sub_nonpos.mpr (mul_nonneg (by norm_num) (C.fee_nonneg_path hw hg x z)))
      (by positivity)

theorem integrated_fee_score (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hw : 0 < w) (hg : 0 < γ) (hp : γ/2 ≤ w * L)
    (hK : C.Budget w γ K) (hrisk : X.Reliable δ) (x : ι → ZMod 2) :
    γ * Fintype.card ι * (1 - δ) - 8 * K ≤
      γ * Fintype.card ι * ∫ z, X.finalCredit L x z ∂X.μ := by
  have hs := (integrable_const (μ := X.μ) (1:ℝ)).indicator (X.measurable_G x (m-1))
  have hf := (hK x).1
  have h := integral_mono_ae ((hs.const_mul (γ * Fintype.card ι)).sub (hf.const_mul 8))
    ((X.credit_integrable hL hr x).const_mul (γ * Fintype.card ι))
    (C.fee_score_ae hL hr hw hg hp x)
  have hm : (∫ z, (X.G x (m-1)).indicator (fun _ => (1:ℝ)) z ∂X.μ) =
      X.μ.real (X.G x (m-1)) := integral_indicator_one (X.measurable_G x (m-1))
  simp only [Pi.sub_apply,integral_sub (hs.const_mul _) (hf.const_mul _),integral_const_mul,hm] at h
  exact le_trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (X.success_mass hrisk x (m-1) le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left (hK x).2 (by norm_num))) h

theorem averaged_fee (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hm : (m:ℝ) ≤ Fintype.card ι) (hb : ∀ j, stageWidth X.stage j ≤ 4)
    (hw : 0 < w) (hg : 0 < γ) (hp : γ/2 ≤ w * L)
    (hK : C.Budget w γ K) (hrisk : X.Reliable δ) :
    10 * (γ * Fintype.card ι * (1 - δ) - 8 * K) -
      20 * γ * Real.exp (L/2) * (m:ℝ) * δ ≤
      γ * (1 + (m:ℝ)/32 + 9 * Fintype.card ι) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    C.integrated_fee_score hL hr hw hg hp hK hrisk x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at h
  have hn : 0 < (Fintype.card (ι → ZMod 2):ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,mul_le_mul_of_nonneg_left (X.limit_bound hL hr hm hb hrisk) hg.le]

end Ledger
end Experiment
end

variable {δ γ w K : ℝ}

section
open LinearStageExecution
namespace Experiment.Ledger
variable [MeasurableSpace A] [MeasurableSpace E] {X : Experiment ι ρ I A E m} (C : X.Ledger)

/-- The lower bound holds before taking an infimum over admissible policies.
No upper price bound or assumption on the rank of the record is needed. -/
theorem appendix_B6_lower (hr : ∀ j, 1 ≤ stageWidth X.stage j)
    (hb : ∀ j, stageWidth X.stage j ≤ 4) (hR : 16 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (hd : 0 < δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ)) :
    γ * Fintype.card ι / 2^17 ≤ K := by
  have hr' : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast hR
  have hm : (m:ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (D2.block_count_bounds X.stage hr (by omega)).2
  obtain ⟨hl,hd',he⟩ := small_error_B6 hr' hd hL
  exact B6_numeric hr' hm hg hd' he
    (C.averaged_fee hl (by linarith) hm hb hw hg hprice hK hrisk)

end Experiment.Ledger
end

end
end PaperMath.Sensors
