module

public import PaperMath.Common.BridgeDualMatch

/-! B.37. Measurable stopped count, with equality to the full number of charged calls in the changed coordinates on successful continuations. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

/-- Number of affected responses in the stopped private observation list. -/
def stoppedCount (D : ι → Bool) (v : Card A ι) :=
  tally D ((v.2.getD ⟨[],[]⟩).reads)

def attenuation (D : ι → Bool) (v : Card A ι) : ℝ := (1/7:ℝ) ^ stoppedCount D v

theorem count_measurable (D : ι → Bool) :
    Measurable (stoppedCount (A := A) D) :=
  (measurable_of_countable (fun o : Option (Note ι (Log ι)) =>
    tally D (o.getD ⟨[],[]⟩).reads)).comp measurable_snd

theorem attenuation_measurable (D : ι → Bool) :
    Measurable (attenuation (A := A) D) :=
  (measurable_of_countable (fun n : ℕ => (1/7:ℝ)^n)).comp (count_measurable D)

variable (e : E) (j : Fin m) (π : Log ι) (s : List SignatureEvent) (D : ι → Bool)
  (hj : completed π = j.val) (hs : safe X.P (X.M.mulVec x) (X.M.mulVec y) e π)
  (hd : X.P.decodePrefix (X.answer x) j.val [] s = some π)

include hj hs hd in
theorem successful_count (hD : X.P.EndsAt j.val D)
    (z : Sample A E ι) (hz : z ∈ X.signed x (m-1) s) :
    stoppedCount D (record X x y e j x z) =
      ∑ i ∈ Finset.univ.filter (fun i => D i = true), X.calls x (m-1) z i := by
  obtain ⟨_,ha,hb,ht⟩ := project X.P (X.M.mulVec x) (X.answer x) (m-1) j.val
    (by omega) s π hd (observedBits x) D hD z hz
  rw [record_eq X x y e j π x hj hs (fun _ _ => rfl) z ha hb]
  change tally D (readout X.P (X.answer x) j.val π (observedBits x) z).2.reads = _
  rw [ht,tally_eq_sum]
  rfl

include hj hs hd in
theorem actual (C : X.Ledger) (hD : X.P.EndsAt j.val D) :
    ∀ᵐ z ∂X.μ, z ∈ X.signed x (m-1) s →
      stoppedCount D (record X x y e j x z) =
        ∑ i ∈ Finset.univ.filter (fun i => D i = true), C.queries x z i := by
  filter_upwards [C.records x] with z hz
  intro hv
  rw [successful_count X x y e j π s D hj hs hd hD z hv]
  obtain ⟨n,H,obs,he,_⟩ := hv
  have ht := X.P.successTrace_eq _ _ _ _ z n H obs he
  have ho := ((hz (m-1) le_rfl n H obs he).2 rfl).1
  simp only [Experiment.calls,Rules.successCalls,ht,successReads,ho,Ledger.queries]

include hj hs hd in
theorem integrated_count (C : X.Ledger) (hD : X.P.EndsAt j.val D) :
    (∫ z in X.signed x (m-1) s, attenuation D (record X x y e j x z) ∂X.μ) =
    ∫ z in X.signed x (m-1) s,
      (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true), C.queries x z i) ∂X.μ := by
  apply setIntegral_congr_ae (X.measurable_signed x (m-1) s)
  filter_upwards [actual X x y e j π s D hj hs hd C hD] with z hz
  intro hv
  rw [attenuation,hz hv]

end Dual

end
end PaperMath.Bridge
