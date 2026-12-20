module

public import PaperMath.Common.BridgeLabelSupport

/-! E.2. Radon–Nikodym density of projected success and its upper bound by the other failure probability. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

open scoped _root_.PaperMath.Bridge.Dual
variable (j : Fin m)

abbrev projected := (X.μ.restrict (X.G x j.val)).map (record X x y j x)

theorem dominated : projected X x y j ≤ stoppedLaw X x y j x :=
  Measure.map_mono Measure.restrict_le_self (record_measurable X x y j x)

theorem density :
    ∃ f : Dual.Card (A × E) ι → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r, r ∉ supported X x y j → f r = 0) ∧
      ∀ g : Dual.Card (A × E) ι → ℝ, (∫ r, f r * g r ∂stoppedLaw X x y j x) =
        ∫ r, g r ∂projected X x y j := by
  let := probability X x y j x
  apply bounded_density (dominated X x y j) (support_measurable X x y j)
  apply (ae_map_iff (record_measurable X x y j x).aemeasurable
    (support_measurable X x y j)).mpr
  filter_upwards [ae_restrict_mem (X.measurable_G x j.val)] with z hz
  exact projections X x y j z hz

theorem failure
    (he : ∀ e H, X.P.expertBit (X.M.mulVec x) e H = X.P.expertBit (X.M.mulVec y) e H)
    (hd : X.answer x j.val ≠ X.answer y j.val)
    (f : Dual.Card (A × E) ι → ℝ) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (hz : ∀ r, r ∉ supported X x y j → f r = 0) :
    (∫ r, f r ∂stoppedLaw X x y j y) ≤ X.μ.real (X.G y (m-1))ᶜ := by
  let := probability X x y j y
  have hS := support_measurable X x y j
  have hi : (∫ r, f r ∂stoppedLaw X x y j y) ≤ (stoppedLaw X x y j y).real (supported X x y j) := by
    rw [← integral_indicator_one hS]
    apply integral_mono_of_nonneg (Eventually.of_forall fun r => (hb r).1)
      ((integrable_const (1:ℝ)).indicator hS)
    refine Eventually.of_forall fun r => ?_
    by_cases h : r ∈ supported X x y j
    · rw [Set.indicator_of_mem h]
      exact (hb r).2
    · rw [Set.indicator_of_notMem h,hz r h]
  apply hi.trans
  rw [stoppedLaw,Measure.real,Measure.map_apply (record_measurable X x y j y) hS]
  exact measureReal_mono (fun z hz => excludes X x y j he hd z hz)

end EqualLabels

end
end PaperMath.Bridge
