module

public import PaperMath.Common.BridgeDualMatch

/-! B.37. The stopped law dominates the successful projection. Its conditional weight vanishes outside a set of failed alternative runs. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

variable (e : E) (j : Fin m) (π : Log ι) (s : List SignatureEvent)

abbrev projected := (X.μ.restrict (X.signed x (m-1) s)).map (record X x y e j x)

theorem dominated : projected X x y e j s ≤ stopLaw X x y e j x :=
  Measure.map_mono Measure.restrict_le_self (record_measurable X x y e j x)

variable (hj : completed π = j.val)
    (hs : safe X.P (X.M.mulVec x) (X.M.mulVec y) e π)
    (hd : X.P.decodePrefix (X.answer x) j.val [] s = some π)

include hj hs hd in
theorem projected_support (z : Sample A E ι) (hz : z ∈ X.signed x (m-1) s) :
    record X x y e j x z ∈ supportSet X x j π := by
  obtain ⟨_,ha,hb,_⟩ := project X.P (X.M.mulVec x) (X.answer x) (m-1) j.val
    (by omega) s π hd (observedBits x) (fun _ => false) (fun _ _ _ _ => rfl) z hz
  exact (characterize X x y e j π x hj hs (fun _ _ => rfl) z).mpr ⟨ha,hb⟩

include hj hs hd in
theorem density :
    ∃ f : Card A ι → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r, r ∉ supportSet X x j π → f r = 0) ∧
      ∀ g : Card A ι → ℝ, (∫ r, f r * g r ∂stopLaw X x y e j x) =
        ∫ r, g r ∂projected X x y e j s := by
  apply bounded_density (dominated X x y e j s) (support_measurable X x j π)
  apply (ae_map_iff (record_measurable X x y e j x).aemeasurable
    (support_measurable X x j π)).mpr
  filter_upwards [ae_restrict_mem (X.measurable_signed x (m-1) s)] with z hz
  exact projected_support X x y e j π s hj hs hd z hz

include hj hs in
theorem fails [Subsingleton E] (hp : ∀ k, k < j.val → X.answer x k = X.answer y k)
    (hb : X.answer x j.val ≠ X.answer y j.val)
    (z : Sample A E ι) (hz : record X x y e j y z ∈ supportSet X x j π) :
    z ∉ X.G y (m-1) := by
  obtain ⟨ha,hv⟩ := (characterize X x y e j π y hj hs hp z).mp hz
  have hc : X.P.Compatible (X.M.mulVec y) z.1.2 [] π := by
    rw [Subsingleton.elim z.1.2 e]
    exact hs.2.2.1
  exact excludes X.P (X.M.mulVec y) (X.answer x) (X.answer y) (m-1) j.val
    (by omega) π (observedBits y) hp hb z hc ha hv

end Dual

end
end PaperMath.Bridge
