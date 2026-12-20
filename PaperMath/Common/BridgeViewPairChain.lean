module

public import PaperMath.Common.BridgeViewPairEvent
public import PaperMath.Common.BridgeViewPairFailure
public import PaperMath.Common.BridgeViewPairProbability

/-! B.49–B.50. Exact stopped comparison and conditional Jensen at a common view of the original experiment. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

open Observation Observation.Experiment ViewTest.Opening

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (z : Sample A E ι) (j : Fin m)

abbrev Stopped (ι : Type*) := Pair.Log (Latent ι) ι (BlockAnswer ι)

variable (x y : Word ι)

abbrev lawAt (q : Word ι) : Measure (Stopped ι) :=
  (model X z j x).fullLaw (observedBits q) (joint X z j x y) X.nonnegative X.le_one

abbrev imageLaw : Measure (Stopped ι) :=
  (model X z j x).projected (observedBits x) (X.answer x j.val) (joint X z j x y)
    X.nonnegative X.le_one

abbrev D := (model X z j x).changed (observedBits x) (observedBits y)

abbrev retained :=
  (model X z j x).freeSet (observedBits x) (X.answer x j.val)

abbrev qA := (oneRun X z j x).real (good X z j x)

abbrev tilted (f : Stopped ι → ℝ) :=
  tilt (Pair.diff (observedBits x) (observedBits y)) f

/-- Equation (B.49) at the specified view. The full laws carry the same
independent latent pair. The last term involves only the first marginal,
and the error on the right only the second marginal. -/
theorem appendix_B49 (hk : key X z j x = key X z j y)
    (hd : restrictRoot X.stage j x ≠ restrictRoot X.stage j y) :
    IsProbabilityMeasure (lawAt X z j x y x) ∧ IsProbabilityMeasure (lawAt X z j x y y) ∧
    ∃ f : Stopped ι → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r, r ∉ (model X z j x).support (X.answer x j.val) → f r = 0) ∧
      (∀ g : Stopped ι → ℝ, Measurable g →
        (∫ r, f r * g r ∂lawAt X z j x y x) = ∫ r, g r ∂imageLaw X z j x y) ∧
      (∫ r, f r ∂lawAt X z j x y y) ≤ err X z j y ∧
      (∫ r, tilted x y f r ∂lawAt X z j x y x) ≤ (∫ r, f r ∂lawAt X z j x y y) ∧
      (∫ r, tilted x y f r ∂lawAt X z j x y x) =
        (∫ w in retained X z j x, (1/7:ℝ) ^ D X z j x y w ∂pairedRun X z j x y) ∧
      (∫ t in good X z j x, (1/7:ℝ) ^ charge X z j x t ∂oneRun X z j x) ≤
        ∫ w in retained X z j x, (1/7:ℝ) ^ D X z j x y w ∂pairedRun X z j x y := by
  obtain ⟨f,hf,hb,hz,he,hr,hc,hi,hn⟩ := (model X z j x).probability_chain
    (observedBits x) (observedBits y) (X.answer x j.val) (joint X z j x y)
    X.nonnegative X.le_one X.low X.high
  refine ⟨inferInstance,inferInstance,f,hf,hb,hz,he,hr.trans (error_bound X z j x y hk hd),
    hc,hi,?_⟩
  exact (same_integral X z j x y (fun n => (1/7:ℝ)^n)).symm.trans_le hn

theorem marginal_discount (hk : key X z j x = key X z j y)
    (hd : restrictRoot X.stage j x ≠ restrictRoot X.stage j y) :
    (∫ t in good X z j x, (1/7:ℝ) ^ charge X z j x t ∂oneRun X z j x) ≤ err X z j y := by
  obtain ⟨_,_,f,_,_,_,_,ha,hb,hc,hd'⟩ := appendix_B49 X z j x y hk hd
  exact hd'.trans (hc.symm.trans_le (hb.trans ha))

/-- Conditional Jensen at the same view, with the actual charge from the
first-root continuation, including its own randomness. -/
theorem appendix_B50 (hk : key X z j x = key X z j y)
    (hd : restrictRoot X.stage j x ≠ restrictRoot X.stage j y)
    (hq : 0 < qA X z j x)
    (hi : IntegrableOn (fun w => (charge X z j x w:ℝ)) (good X z j x) (oneRun X z j x)) :
    0 < err X z j y ∧
      qA X z j x * Real.exp (-(Real.log 7) *
        ((∫ w in good X z j x, (charge X z j x w:ℝ) ∂oneRun X z j x) / qA X z j x))
        ≤ err X z j y :=
  Observation.View.appendix_B50 ((single X z j x).mc _) _ hi hq
    (marginal_discount X z j x y hk hd)

theorem zero_error (hk : key X z j x = key X z j y)
    (hd : restrictRoot X.stage j x ≠ restrictRoot X.stage j y)
    (hq : 0 < qA X z j x) (he : err X z j y = 0) :
    ¬IntegrableOn (fun w => (charge X z j x w:ℝ)) (good X z j x) (oneRun X z j x) :=
  fun hi => (appendix_B50 X z j x y hk hd hq hi).1.ne he.symm

end PairLaw
end ViewTest

end
end PaperMath.Bridge
