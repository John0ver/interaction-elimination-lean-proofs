module

public import PaperMath.Appendix.C1

/-! Conditional C.1 on prior records in any measurable space, including null events. -/
@[expose] public section
namespace PaperMath.CandidateVerifier.Exact
noncomputable section
open scoped Classical
open BSC FiniteStopping CandidateTrials FiniteProductLaw MeasureTheory ProbabilityTheory


variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : Ω → Y}
    {B : Set Y}

/-- Integrate against any measurable set of prior records. No division
by the mass of a single record is needed. -/
theorem on_records {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} {w : Ω → Fin N → α}
    {p : α → ℝ} (hw : Measurable w) (hind : IndepFun w r μ)
    (hlaw : ∀ v, μ.real (w ⁻¹' {v}) = weight p v)
    (hB : MeasurableSet B) (f : (Fin N → α) → ℝ) :
    (∫ ω in r ⁻¹' B, f (w ω) ∂μ) = μ.real (r ⁻¹' B) * expect p f := by
  have hm : Measurable f := measurable_of_finite f
  rw [← integral_map hw.aemeasurable hm.aestronglyMeasurable,
    integral_fintype Integrable.of_finite,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hv := measurableSet_singleton v
  have eq : ((μ.restrict (r ⁻¹' B)).map w).real {v} =
      weight p v * μ.real (r ⁻¹' B) := by
    rw [← hlaw,measureReal_def,Measure.map_apply hw hv,
      Measure.restrict_apply (hw hv),hind.measure_inter_preimage_eq_mul _ _ hv hB,
      ENNReal.toReal_mul]
    rfl
  rw [eq,smul_eq_mul]
  ring

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {q p : ι → ℝ} {z : ι → ZMod 2} {D : Set (ι → ZMod 2)}
    {t : ℝ} {H : ℕ}

/-- Every history on which the proposal and test parameters have been
fixed inherits the C.1 guarantee when followed by a fresh trial tape. -/
theorem conditional (G : Guarantees q p z D t H)
    (x : ι → ZMod 2)
    (w : Ω → Fin (verificationTrials t H) → Trial ι (verificationTrials t H))
    (hw : Measurable w) (hind : IndepFun w r μ)
    (hlaw : ∀ v, μ.real (w ⁻¹' {v}) = weight (trialLaw q p x z (verificationTrials t H)) v)
    (hB : MeasurableSet B) :
    let T := verificationTrials t H
    let g := μ.real (r ⁻¹' B)
    let accept := ∫ ω in r ⁻¹' B, verifierAccept p T (w ω) ∂μ
    (x = z → g * (9/10) ≤ accept) ∧
    (x ∈ D → x ≠ z → accept ≤ g * Real.exp (-(H:ℝ))) ∧
    (∫ ω in r ⁻¹' B, verifierCalls p T (w ω) ∂μ) ≤
      g * ((2 ^ 28:ℝ) * (t * (H:ℝ) + Real.log (2 + t * (H:ℝ)))) ∧
    (∀ ω, verifierCalls p T (w ω) ≤
      (2^28:ℝ) * (t * (H:ℝ)) * Real.log (2 + t * (H:ℝ))) := by
  intro T g acc
  have hg : 0 ≤ g := measureReal_nonneg
  have ha : acc = g * expect (trialLaw q p x z T) (verifierAccept p T) :=
    on_records hw hind hlaw hB _
  rw [ha,on_records hw hind hlaw hB (verifierCalls p T)]
  refine ⟨?_,fun hx he => mul_le_mul_of_nonneg_left (G.false_accept x hx he) hg,
    mul_le_mul_of_nonneg_left (G.expected_calls x) hg,fun ω => G.pathwise_calls (w ω)⟩
  rintro rfl
  exact mul_le_mul_of_nonneg_left G.true_accept hg

end
end PaperMath.CandidateVerifier.Exact
