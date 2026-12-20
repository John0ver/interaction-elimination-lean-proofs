module

public import PaperMath.Common.BridgeDualDensity

/-! B.37. The integral of any bounded conditional weight is at most the actual world-wise failure probability. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

variable [Subsingleton E] (e : E) (j : Fin m) (π : Log ι)
    (hj : completed π = j.val)
    (hs : safe X.P (X.M.mulVec x) (X.M.mulVec y) e π)
    (hp : ∀ k, k < j.val → X.answer x k = X.answer y k)

include hj hs hp in
theorem failure (hd : X.answer x j.val ≠ X.answer y j.val)
    (f : Card A ι → ℝ) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (hz : ∀ r, r ∉ supportSet X x j π → f r = 0) :
    (∫ r, f r ∂stopLaw X x y e j y) ≤ X.μ.real (X.G y (m-1))ᶜ := by
  have hS := support_measurable X x j π
  have hi : (∫ r, f r ∂stopLaw X x y e j y) ≤ (stopLaw X x y e j y).real (supportSet X x j π) := by
    rw [← integral_indicator_one hS]
    apply integral_mono_of_nonneg (Eventually.of_forall fun r => (hb r).1)
      ((integrable_const (1:ℝ)).indicator hS)
    refine Eventually.of_forall fun r => ?_
    by_cases h : r ∈ supportSet X x j π
    · rw [Set.indicator_of_mem h]
      exact (hb r).2
    · rw [Set.indicator_of_notMem h,hz r h]
  apply hi.trans
  rw [stopLaw,Measure.real,Measure.map_apply (record_measurable X x y e j y) hS]
  exact measureReal_mono (fun z hz => fails X x y e j π hj hs hp hd z hz)

end Dual

end
end PaperMath.Bridge
