module

public import PaperMath.Common.BridgeViewCut

/-! B.49. Success without a paid bit projects to the joint record with no additional observations. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

variable {ι β Ω : Type*} [Fintype ι] [Countable β] [MeasurableSpace Ω]

/-- Both latent worlds are drawn before the observations and carried in Ω.
Each signal is private abandonment at the fixed public start. -/
structure Pair (ι β Ω : Type*) [MeasurableSpace Ω] where
  S : Opening ι β
  left : Ω → Bool
  right : Ω → Bool
  ml : Measurable left
  mr : Measurable right

namespace Pair
variable (R : Pair ι β Ω)

def abort (z : Ω) := R.left z || R.right z

omit [Fintype ι] [Countable β] in
theorem ma : Measurable R.abort :=
  (measurable_of_countable (fun k : Bool × Bool => k.1 || k.2)).comp (R.ml.prodMk R.mr)

abbrev rule := R.S.gate R.abort

omit [Fintype ι] [Countable β] in
theorem policy : R.rule.MeasurablePolicy := R.S.gate_measurable R.ma

abbrev Log (Ω ι β : Type*) := Record Ω ι (Option β)

variable (x : ι → Bool) (v : β)

abbrev record := point R.rule (fun _ => none) 0 [] x
abbrev domain := alive R.rule (fun _ => none) 0 [] x

/-- The first draw reaches v with no paid bit, without yet testing the
other expert's private decision. -/
def freeSet : Set (Ω × Stream ι) :=
  {z | R.left z.1 = false ∧ ∃ r, R.S.trace x z.2 = some ⟨some v,r⟩}

def support : Set (Log Ω ι β) :=
  {r | R.left r.1 = false ∧ (R.right r.1 = true ∨ r.2.value = some v)}

/-- Count on this event only. Every response in the list is new,
because the agent's past is already in the common opening. -/
def calls (z : Ω × Stream ι) :=
  ((R.S.trace x z.2).getD ⟨none,[]⟩).reads.length

omit [Fintype ι] [Countable β] in
theorem ms : MeasurableSet (R.support v) :=
  ((measurableSet_singleton false).preimage (R.ml.comp measurable_fst)).inter
    (((measurableSet_singleton true).preimage (R.mr.comp measurable_fst)).union
      (answer_measurable (some v)))

theorem mrec : Measurable (R.record x) :=
  point_measurable _ R.policy _ _ _ _

theorem mtrace :
    Measurable (fun z : Ω × Stream ι => R.S.trace x z.2) :=
  (chosen_measurable _ (R.S.gate_measurable (d := fun _ : Unit => false) measurable_const)
    (fun _ => none) 0 [] x).comp (measurable_const.prodMk measurable_snd)

theorem mf : MeasurableSet (R.freeSet x v) := by
  have h : R.freeSet x v =
      {z : Ω × Stream ι | R.left z.1 = false} ∩
      ⋃ r : Reads ι, {z | R.S.trace x z.2 = some ⟨some v,r⟩} := by
    ext z
    simp [freeSet]
  rw [h]
  exact ((measurableSet_singleton false).preimage (R.ml.comp measurable_fst)).inter
    (MeasurableSet.iUnion fun r => (measurableSet_singleton _).preimage (R.mtrace x))

theorem mc : Measurable (R.calls x) :=
  (measurable_of_countable (fun t : Option (Note ι (Option β)) =>
    (t.getD ⟨none,[]⟩).reads.length)).comp (R.mtrace x)

omit [Fintype ι] [Countable β] in
theorem project (z : Ω × Stream ι) (hz : z ∈ R.freeSet x v) :
    z ∈ R.domain x ∧ R.record x z ∈ R.support v ∧
      (R.record x z).2.reads.length ≤ R.calls x z := by
  obtain ⟨ha,r,hr⟩ := hz
  cases hb : R.right z.1 with
  | true =>
    have h := R.S.early R.abort x z (by simp [abort,hb])
    unfold Opening.read at h
    simp [domain,alive,record,point,rule,h,support,ha,hb]
  | false =>
    have h := (R.S.common R.abort x z (by simp [abort,ha,hb])).trans hr
    unfold Opening.read at h
    simp [domain,alive,record,point,rule,h,support,ha,hb,calls,hr]

end Pair

end PairLaw
end ViewTest

end
end PaperMath.Bridge
