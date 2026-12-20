module

public import PaperMath.Common.BridgeDualTransfer
public import PaperMath.Common.BridgeDualCount
public import PaperMath.Common.BridgeDualDensity

/-! B.37. One factor 1/7 for each affected observation before stopping, and the same density under the two laws. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

variable [Subsingleton E] (e : E) (j : Fin m) (π : Log ι) (D : ι → Bool)
  (hj : completed π = j.val) (hs : safe X.P (X.M.mulVec x) (X.M.mulVec y) e π)
  (hp : ∀ k, k < j.val → X.answer x k = X.answer y k)

omit [Subsingleton E] in
theorem lift_tilt (f : Card A ι → ℝ) :
    liftTest X x j π (fun r => attenuation D r * f r) =
      tilt D (liftTest X x j π f) := by
  funext r
  simp only [liftTest,tilt]
  split
  · rfl
  · rw [mul_zero]

include hj hs hp in
theorem compare (hc : X.P.Covers j.val (observedBits x) (observedBits y) D)
    (f : Card A ι → ℝ) (hf : Measurable f) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (hz : ∀ r, r ∉ supportSet X x j π → f r = 0) :
    (∫ r, attenuation D r * f r ∂stopLaw X x y e j x) ≤
      ∫ r, f r ∂stopLaw X x y e j y := by
  have ht : Measurable (fun r => attenuation D r * f r) :=
    (attenuation_measurable D).mul hf
  have hzero : ∀ r, r ∉ supportSet X x j π → attenuation D r * f r = 0 :=
    fun r hr => by rw [hz _ hr,mul_zero]
  rw [transfer X x y e j π x hj hs (fun _ _ => rfl) ht hzero,
    transfer X x y e j π y hj hs hp hf hz,lift_tilt]
  exact likelihood X.P X.measurable X.privateA X.nonnegative X.le_one
    (X.answer x) j.val π (observedBits x) (observedBits y) D hc X.low X.high
    (lift_measurable X x j π hf) (lift_bounds X x j π hb)

omit [Subsingleton E] in
theorem projected_integral (s : List SignatureEvent) (f : Card A ι → ℝ)
    (he : ∀ g : Card A ι → ℝ, (∫ r, f r * g r ∂stopLaw X x y e j x) =
        ∫ r, g r ∂projected X x y e j s) :
    (∫ r, attenuation D r * f r ∂stopLaw X x y e j x) =
      ∫ z in X.signed x (m-1) s, attenuation D (record X x y e j x z) ∂X.μ := by
  have h := he (attenuation D)
  rw [projected,integral_map (record_measurable X x y e j x).aemeasurable
    (attenuation_measurable D).aestronglyMeasurable] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)

end Dual

end
end PaperMath.Bridge
