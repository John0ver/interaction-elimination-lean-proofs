module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import PaperMath.Common.BridgeScriptVirtual

/-! B.14–B.16. A bounded measurable Radon–Nikodym density of a retained submeasure. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter


namespace ScriptLaw

/-- A version of the density with a pointwise bound even at null records
and with exact support on the indicated chosen-answer event. -/
theorem bounded_density {Ω : Type*} [MeasurableSpace Ω]
    {ν μ : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (h : ν ≤ μ) {S : Set Ω} (hS : MeasurableSet S) (hs : ∀ᵐ z ∂ν, z ∈ S) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      (∀ z, z ∉ S → f z = 0) ∧
      ∀ g : Ω → ℝ, (∫ z, f z * g z ∂μ) = ∫ z, g z ∂ν := by
  let d := S.indicator (fun z => min (ν.rnDeriv μ z) 1)
  have hd : Measurable d := ((ν.measurable_rnDeriv μ).min measurable_const).indicator hS
  have hb (z) : d z ≤ 1 := by
    by_cases hz : z ∈ S
    · unfold d
      rw [Set.indicator_of_mem hz]
      exact min_le_right _ _
    · simp [d,hz]
  have he : μ.withDensity d = ν := by
    have ht : (fun z => min (ν.rnDeriv μ z) 1) =ᵐ[μ] ν.rnDeriv μ := by
      filter_upwards [Measure.rnDeriv_le_one_of_le h] with z hz
      exact min_eq_left hz
    unfold d
    rw [withDensity_indicator hS,← restrict_withDensity hS,
      withDensity_congr_ae ht,Measure.withDensity_rnDeriv_eq _ _
        (Measure.absolutelyContinuous_of_le h),Measure.restrict_eq_self_of_ae_mem hs]
  refine ⟨fun z => (d z).toReal,hd.ennreal_toReal,fun z =>
    ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono (by simp) (hb z)).trans_eq ENNReal.toReal_one⟩,
    fun z hz => by simp [d,hz],?_⟩
  intro g
  rw [← he,integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun z => (hb z).trans_lt (by simp))]
  simp only [smul_eq_mul]

end ScriptLaw

end
end PaperMath.Bridge
