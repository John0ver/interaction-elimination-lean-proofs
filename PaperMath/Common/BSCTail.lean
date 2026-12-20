module

public import PaperMath.Common.BSCNumerics
public import Mathlib.Probability.Moments.SubGaussian

/-! The actual bounded-independent-sum Hoeffding step in (C.5). -/
@[expose] public section
namespace PaperMath
namespace BSC
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Independent increments in [-log 7,log 7] with mean at least 1/8
have the lower-tail estimate used at the finite bit-test cap. -/
theorem lower_tail_of_bounded_independent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (hindep : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-Real.log 7) (Real.log 7))
    (hmean : ∀ i, (1 : ℝ) / 8 ≤ ∫ ω, X i ω ∂μ)
    (A : ℝ) (hA : 16 * A ≤ (n : ℝ)) :
    μ.real {ω | (∑ i, X i ω) < A} ≤
      Real.exp (-(n : ℝ) / (512 * Real.log 7 ^ 2)) := by
  let Y : Fin n → Ω → ℝ := fun i ω => (∫ v, X i v ∂μ) - X i ω
  let c : ℝ≥0 := (‖Real.log 7 - -Real.log 7‖₊ / 2) ^ 2
  have hlog : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
  have hc : (c : ℝ) = Real.log 7 ^ 2 := by
    change (‖Real.log 7 - -Real.log 7‖ / (2 : ℝ)) ^ 2 = _
    rw [Real.norm_of_nonneg (by linarith)]
    ring
  have hYindep : iIndepFun Y μ := hindep.comp
    (fun i x => (∫ v, X i v ∂μ) - x) (fun _ => by fun_prop)
  have hY : ∀ i, HasSubgaussianMGF (Y i) c μ := by
    intro i
    have h := (hasSubgaussianMGF_of_mem_Icc (hX i) (hbound i)).neg
    apply h.congr
    exact Filter.Eventually.of_forall (fun ω => by dsimp [Y]; ring)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYindep
    (s := Finset.univ) (c := fun _ => c) (fun i _ => hY i)
    (show (0 : ℝ) ≤ (n : ℝ) / 16 by positivity)
  have hmeans : (n : ℝ) / 8 ≤ ∑ i : Fin n, ∫ ω, X i ω ∂μ := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmean i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div] using hh
  have hsub : {ω | (∑ i, X i ω) < A} ⊆ {ω | (n : ℝ) / 16 ≤ ∑ i, Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib]
    change (∑ i, X i ω) < A at hω
    linarith
  have hden : ((∑ _ : Fin n, c : ℝ≥0) : ℝ) = (n : ℝ) * Real.log 7 ^ 2 := by
    simp [hc]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : -((n : ℝ) / 16) ^ 2 / (2 * (n : ℝ) * Real.log 7 ^ 2) =
      -(n : ℝ) / (512 * Real.log 7 ^ 2) := by
    field_simp
    ring
  apply (measureReal_mono hsub).trans
  simpa only [hden, ← mul_assoc, he] using h

/-- Both inequalities in (C.5) at the actual finite cap. The caller supplies
the measurable independent BSC increments, not the claimed tail probability. -/
theorem lower_tail_at_bitTestCap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ) (hT : 1 ≤ T)
    (X : Fin (bitTestCap T) → Ω → ℝ) (hindep : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-Real.log 7) (Real.log 7))
    (hmean : ∀ i, (1 : ℝ) / 8 ≤ ∫ ω, X i ω ∂μ) :
    μ.real {ω | (∑ i, X i ω) < Real.log (10 * (T : ℝ))} ≤
      Real.exp (-(bitTestCap T : ℝ) / (512 * Real.log 7 ^ 2)) ∧
    Real.exp (-(bitTestCap T : ℝ) / (512 * Real.log 7 ^ 2)) ≤ (1 : ℝ) / 16 := by
  exact ⟨lower_tail_of_bounded_independent μ (by dsimp [bitTestCap]; omega)
    X hindep hX hbound hmean _ (bitTestCap_ge_threshold T hT),
    bitTestCap_exponential_bound T hT⟩

end
end BSC
end PaperMath
