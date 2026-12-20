module

public import PaperMath.Common.StageLimit

/-! From the bounded score to the original expected fee. On failure only
nonnegativity of the fee is used. On success all observations and all paid
bits come from the actual ledger for this very input and sample. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

variable {L R w γ K δ : ℝ}

omit [Fintype ι] in
theorem successful_score (hR : 0 < R) (L : ℝ) (u : BlockAnswer ι)
    (H : Public ι) (o : List (ι × Bool)) :
    R - stageCost L H o ≤ R * score L R u (some (.chosen u H o)) := by
  rw [score]
  split_ifs with h
  · exact le_of_eq (by field_simp)
  · have h' : R < stageCost L H o := lt_of_not_ge (fun a => h ⟨rfl,a⟩)
    linarith

omit [Fintype ι] in
theorem cost_vs_price (hL : 0 < L) (hg : 0 < γ) (hp : γ/2 ≤ w * L)
    (H : Public ι) (o : List (ι × Bool)) :
    γ * stageCost L H o ≤ 8 * (γ * (paidLength H:ℝ) + w * o.length) := by
  have h : γ * (4/L) ≤ 8 * w := by
    rw [← mul_div_assoc,div_le_iff₀ hL]
    linarith
  unfold stageCost
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg o.length),
    mul_nonneg hg.le (Nat.cast_nonneg (paidLength H))]

namespace Ledger
variable {X} (C : X.Ledger)

theorem fee_nonneg_path (hw : 0 < w) (hg : 0 < γ) (x : ι → ZMod 2) (z : Sample A E ι) :
    0 ≤ C.fee w γ x z := by unfold fee; positivity

theorem fee_score_ae (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hw : 0 < w) (hg : 0 < γ) (hp : γ/2 ≤ w * L) (x : ι → ZMod 2) :
    ∀ᵐ z ∂X.μ, γ * Fintype.card ι * (X.G x (m-1)).indicator (fun _ => (1:ℝ)) z -
        8 * C.fee w γ x z ≤ γ * Fintype.card ι * X.finalCredit L x z := by
  filter_upwards [C.records x] with z hz
  by_cases h : z ∈ X.G x (m-1)
  · obtain ⟨n,H,o,he,ht⟩ := X.P.successTrace_witness _ _ _ _ z h
    obtain ⟨ho,hb⟩ := (hz (m-1) le_rfl n H o he).2 rfl
    have hfee : C.fee w γ x z = γ * (paidLength H:ℝ) + w * o.length := by
      unfold fee queries
      rw [hb,ho,sum_queries]
    rw [Set.indicator_of_mem h,hfee,finalCredit,ht]
    have hs := mul_le_mul_of_nonneg_left (successful_score hr L (X.answer x (m-1)) H o) hg.le
    linarith only [hs,cost_vs_price hL hg hp H o]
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

end
end PaperMath.Observation.Experiment
