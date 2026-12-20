module

public import PaperMath.Common.SingletonCharge
public import PaperMath.Common.SingletonMajority

/-! H.20 and H.12. A common exponential support line at ln(R/δ)
sums over original stopped records, without conditioning on success.
It gives the paper's constant with slack. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open MeasureTheory BoundedBlock
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] {X : Experiment ι ρ A E m}
  (C : X.Ledger) {δ w γ K : ℝ}

theorem averaged_charge (hM : X.M = 0) (hs : Function.Bijective X.stage)
    (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) {a : ℝ} (ha : 0 ≤ a) :
    (Fintype.card ι:ℝ) * (7/8 * (a+1)) - Real.log 7 * (K/w) ≤ Real.exp a * δ := by
  have hh (x) : (Fintype.card ι:ℝ) * (7/8 * (a+1)) - Real.log 7 * (K/w) ≤
      Real.exp a * ∑ i, X.penalty x i := by
    have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      C.linear_charge hM he hrisk hw hg hK x i ha
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum,← Finset.mul_sum] at ht
    exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (C.meanQueries_le hw hg hK x)
      (Real.log_pos (by norm_num : (1:ℝ)<7)).le)).trans ht
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hh x
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at h
  have hn : 0 < (Fintype.card (ι → ZMod 2):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  exact h.trans ((mul_le_mul_of_nonneg_left (X.appendix_H19 hs hrisk)
    (Real.exp_pos _).le).trans_eq (by ring))

theorem appendix_H12 (hR : 16 ≤ Fintype.card ι) (hM : X.M = 0)
    (hs : Function.Bijective X.stage) (hd : 0 < δ) (he : δ ≤ 1/8)
    (hrisk : X.Reliable δ) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    7 * w * Fintype.card ι / (64 * Real.log 7) * Real.log (Fintype.card ι / δ) ≤ K := by
  have hl := at_least_four hR hd he
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have h0 : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have h := C.averaged_charge hM hs he hrisk hw hg hK (le_trans (by norm_num) hl)
  rw [Real.exp_log (by positivity),div_mul_cancel₀ _ hd.ne'] at h
  have hq : 7 * Fintype.card ι * Real.log (Fintype.card ι / δ) ≤ 64 * Real.log 7 * (K/w) := by
    linarith only [h,mul_le_mul_of_nonneg_left hl h0.le,h0]
  rw [← mul_div_assoc,le_div_iff₀ hw] at hq
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hq]

end
end PaperMath.Observation.Experiment.Ledger
