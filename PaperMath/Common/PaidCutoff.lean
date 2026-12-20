module

public import PaperMath.Common.SignatureEvents

/-! B.1 and B.21. An indicator inequality controls the discarded paths
using the expectation of actual paid bits on all paths. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Filter Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E m} {w γ K δ : ℝ}

namespace Ledger
variable (C : X.Ledger)

theorem meanPaid_nonneg (x : ι → ZMod 2) : 0 ≤ C.meanPaid x :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

theorem meanQueries_nonneg (x : ι → ZMod 2) (i : ι) : 0 ≤ C.meanQueries x i :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

theorem meanPaid_le (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) : C.meanPaid x ≤ K / γ := by
  rw [le_div_iff₀ hg, mul_comm]
  exact (le_add_of_nonneg_right (mul_nonneg hw.le
    (Finset.sum_nonneg fun i _ => C.meanQueries_nonneg x i))).trans (C.budget_split hw hg hK x)

theorem meanQueries_le (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) : (∑ i, C.meanQueries x i) ≤ K / w := by
  rw [le_div_iff₀ hw, mul_comm]
  exact (le_add_of_nonneg_left (mul_nonneg hg.le (C.meanPaid_nonneg x))).trans
    (C.budget_split hw hg hK x)

theorem paid_cutoff (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hrisk : X.Reliable δ) (x : ι → ZMod 2) (ℓ : ℕ)
    (U : Set (Sample A E ι)) (hU : MeasurableSet U)
    (hkeep : ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → C.paid x z ≤ ℓ → z ∈ U) :
    1 - δ - (K/γ) / ((ℓ:ℝ)+1) ≤ X.μ.real U := by
  let G := X.G x (m-1)
  let f := fun _ : Sample A E ι => (1:ℝ)
  let c := fun z => (C.paid x z : ℝ) / ((ℓ:ℝ)+1)
  have hi : Integrable f X.μ := integrable_const _
  have hc : Integrable c X.μ := (C.paid_integrable hw.le hg hK x).div_const _
  have hpt : G.indicator f ≤ᵐ[X.μ] U.indicator f + c := by
    filter_upwards [hkeep] with z hz
    have hcn : 0 ≤ c z := by unfold c; positivity
    rw [Pi.add_apply]
    by_cases h : z ∈ G
    · rw [Set.indicator_of_mem h]
      by_cases hu : z ∈ U
      · rw [Set.indicator_of_mem hu]
        exact le_add_of_nonneg_right hcn
      · have hn : ℓ + 1 ≤ C.paid x z := Nat.lt_of_not_ge (fun hl => hu (hz h hl))
        rw [Set.indicator_of_notMem hu,zero_add]
        change (1:ℝ) ≤ (C.paid x z : ℝ) / ((ℓ:ℝ)+1)
        rw [le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast hn
    · rw [Set.indicator_of_notMem h]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) hcn
  have hint := integral_mono_ae (hi.indicator (X.measurable_G x (m-1))) ((hi.indicator hU).add hc) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (hi.indicator hU) hc, integral_indicator (X.measurable_G x (m-1)),
    integral_indicator hU] at hint
  simp only [f,c,setIntegral_const,smul_eq_mul,mul_one,integral_div] at hint
  have hm := div_le_div_of_nonneg_right (C.meanPaid_le hw hg hK x)
    (by positivity : 0 ≤ (ℓ:ℝ)+1)
  unfold meanPaid at hm
  linarith only [hint,hm,X.success_mass hrisk x (m-1) le_rfl]

theorem first_mass (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hrisk : X.Reliable δ) (x : ι → ZMod 2) (hm : 0 < m) :
    1 - δ - K/γ ≤ X.μ.real (X.signed x 0 [.completion]) := by
  simpa using C.paid_cutoff hw hg hK hrisk x 0 (X.signed x 0 [.completion])
    (X.measurable_signed _ _ _) (by simpa using C.first_free x hm)

end Ledger
end
end PaperMath.Observation.Experiment
