module

public import PaperMath.Common.BridgeViewPairIntegral

/-! B.51. The local lower bound along the stopped change-of-measure route of the paper. -/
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

variable (x : Word ι) (hb : stageWidth X.stage j ≤ 4)

/-- B.51 at an actual realized view, via the common stopped density,
the conditional integral over the first root and Jensen's inequality. -/
theorem local_bound (hf : (slice X z j x hb).finite)
    (hh : 1/2 ≤ (slice X z j x hb).entropy)
    (hs : (slice X z j x hb).paid + (slice X z j x hb).error ≤ (1/1024)/2) :
    0 < (slice X z j x hb).error ∧
    Real.log ((1/1024) / (2 * (slice X z j x hb).error)) / (32 * Real.log 7)
      ≤ (slice X z j x hb).reads := by
  obtain ⟨a,b,hka,hkb,hd,ha,hb'⟩ := heavy X z j x hb hh
  obtain ⟨hi,hn⟩ := integral_charge X z j x a hb hka hf (lt_of_lt_of_le (by norm_num) ha)
  have ht := marginal_discount X z j a b (hka.symm.trans hkb) hd
  exact Observation.View.appendix_B51 ((single X z j a).mc (observedBits a)) _ hi
    ha hb' hs (slice X z j x hb).paid_nn (remainder X z j x a hb hka) ht
    (error_share X z j x b hb hkb) hn

end PairLaw
end ViewTest

end
end PaperMath.Bridge
