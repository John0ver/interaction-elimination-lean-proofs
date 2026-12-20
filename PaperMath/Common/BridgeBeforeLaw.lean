module

public import PaperMath.Common.BridgeBeforeEvent
public import PaperMath.Common.BridgeBeforeEnd

/-! B.2. The full laws are probabilities. The stopped projection is dominated and admits one bounded conditional density. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Before

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

theorem normalized (C : X.Ledger) (hend : ∀ q, ∀ᵐ z ∂X.μ, ∃ H, endpoint C q z H)
    (q : ι → ZMod 2) (hq : q = x ∨ q = y) :
    IsProbabilityMeasure (stopLaw X x y q) := by
  have hm : ∀ᵐ z ∂X.μ, z ∈ domain X x y q := by
    filter_upwards [hend q] with z hz
    obtain ⟨H,_,n,hn⟩ := hz
    exact retained X.P (X.M.mulVec x) (X.M.mulVec y) (X.M.mulVec q) z.1.1 z.1.2
      (X.answer q) (observedBits q) z.2 (m-1) n
      (hq.imp (congrArg X.M.mulVec) (congrArg X.M.mulVec)) hn
  constructor
  change ((X.μ.restrict (domain X x y q)).map (view X x y q)) Set.univ = 1
  rw [Measure.restrict_eq_self_of_ae_mem hm,Measure.map_apply (view_measurable X x y q)
    MeasurableSet.univ,Set.preimage_univ,measure_univ]

abbrev projection : Measure (StopRecord A E ι) :=
  (X.μ.restrict (E₀ X x)).map (view X x y x)

theorem dominated : projection X x y ≤ stopLaw X x y x := by
  change (X.μ.restrict _).map _ ≤ (X.μ.restrict (domain X x y x)).map (view X x y x)
  apply Measure.map_mono _ (view_measurable X x y x)
  apply Measure.restrict_mono_set
  exact fun z hz => (project_E₀ X x y z hz).1

theorem density :
    ∃ f : StopRecord A E ι → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r, r ∉ supportSet X x y → f r = 0) ∧
      ∀ g : StopRecord A E ι → ℝ, (∫ r, f r * g r ∂stopLaw X x y x) =
        ∫ r, g r ∂projection X x y := by
  apply bounded_density (dominated X x y) (support_measurable X x y)
  apply (ae_map_iff (view_measurable X x y x).aemeasurable
    (support_measurable X x y)).mpr
  filter_upwards [ae_restrict_mem (X.measurable_signed x 0 [.completion])] with z hz
  exact (project_E₀ X x y z hz).2.1

end Before

end
end PaperMath.Bridge
