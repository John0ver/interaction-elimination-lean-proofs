module

public import PaperMath.Common.AcquisitionRecord
public import PaperMath.Common.PaidCutoff

/-! H.1 and H.8. Average over a uniform word for each fixed initial
agent bit. This integrates over every private tape and the full stream. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open MeasureTheory Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E m} (C : X.Ledger) {w γ δ K : ℝ}

def meanCount : ℝ :=
  (∑ x, (C.meanPaid x + ∑ i, C.meanQueries x i)) / Fintype.card (ι → ZMod 2)

theorem integrated_count (hC : ∀ x, Integrable (C.count x) X.μ) (hrisk : X.Reliable δ) :
    ((Fintype.card ι:ℝ)+1)*(1-δ) * Fintype.card (ι → ZMod 2) ≤
      2 * (∑ x, ∫ z, C.count x z ∂X.μ) + 2 * Fintype.card (ι → ZMod 2) := by
  let R : ℝ := Fintype.card ι
  let M : ℝ := Fintype.card (ι → ZMod 2)
  let f (x) := (X.G x (m-1)).indicator (fun _ => (1:ℝ))
  have hf (x) : Integrable (fun z => (R+1) * f x z) X.μ :=
    ((integrable_const _).indicator (X.measurable_G x (m-1))).const_mul _
  have hg := integrable_finsetSum Finset.univ (fun x _ => hC x)
  have hi := integral_mono_ae (integrable_finsetSum Finset.univ (fun x _ => hf x))
    ((hg.const_mul 2).add (integrable_const (2*M))) C.pointwise
  change (∫ z, ∑ x, (R+1)*f x z ∂X.μ) ≤
    ∫ z, 2 * (∑ x, C.count x z) + 2*M ∂X.μ at hi
  rw [integral_finsetSum _ (fun x _ => hf x),
    integral_add (hg.const_mul _) (integrable_const _),integral_const_mul,
    integral_finsetSum _ (fun x _ => hC x),integral_const,probReal_univ,one_smul] at hi
  have hx (x) : (R+1)*(1-δ) ≤ ∫ z, (R+1) * f x z ∂X.μ := by
    rw [integral_const_mul,show (∫ z, f x z ∂X.μ) = X.μ.real (X.G x (m-1)) from
      integral_indicator_one (X.measurable_G x (m-1))]
    exact mul_le_mul_of_nonneg_left (X.success_mass hrisk x (m-1) le_rfl)
      (by unfold R; positivity)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun x _ => hx x
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at hh
  exact hh.trans hi

theorem acquisition_bound (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hrisk : X.Reliable δ) :
    (((Fintype.card ι:ℝ)+1)*(1-δ) - 2)/2 ≤ C.meanCount := by
  have hp (x) := C.paid_integrable hw.le hg hK x
  have hq (x i) := C.queries_integrable hw hg.le hK x i
  have hu (x) := integrable_finsetSum Finset.univ (fun i _ => hq x i)
  have ht := C.integrated_count (fun x => (hp x).add (hu x)) hrisk
  have he (x) : (∫ z, C.count x z ∂X.μ) = C.meanPaid x + ∑ i, C.meanQueries x i := by
    unfold count
    rw [integral_add (hp x) (hu x),integral_finsetSum _ (fun i _ => hq x i)]
    rfl
  simp_rw [he] at ht
  unfold meanCount
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  linarith

theorem appendix_H1 (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hd : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    (Fintype.card ι:ℝ)/4 ≤ C.meanCount ∧
    (Fintype.card ι:ℝ)/4 * min γ w ≤ K := by
  have hr : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast hR
  have hl : (Fintype.card ι:ℝ)/4 ≤ C.meanCount := by
    apply le_trans _ (C.acquisition_bound hw hg hK hrisk)
    linarith only [hr,mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (Fintype.card ι:ℝ)+1 by positivity)]
  have hb (x) : (C.meanPaid x + ∑ i, C.meanQueries x i) * min γ w ≤ K := by
    rw [mul_comm,mul_add]
    exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (C.meanPaid_nonneg x))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg
        fun i _ => C.meanQueries_nonneg x i))).trans (C.budget_split hw hg hK x)
  refine ⟨hl,(mul_le_mul_of_nonneg_right hl (le_min hg.le hw.le)).trans ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hb x
  rw [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm _ K] at h
  rw [meanCount,div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact h

end
end PaperMath.Observation.Experiment.Ledger
