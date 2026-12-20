module

public import PaperMath.Common.BridgeBeforeTrace
public import PaperMath.Common.BridgeKernelExact
public import PaperMath.Appendix.BPositiveFee

/-! B.1–B.2. Project the event of an unpaid correct first submission, and retain the exact prefix count or the earlier empty record. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Before

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

abbrev StopRecord (A E ι : Type*) := Record (A × E) ι (Option (BlockAnswer ι))

abbrev Q := first X.P (X.M.mulVec x) (X.M.mulVec y)

abbrev E₀ := X.signed x 0 [.completion]

abbrev view (q : ι → ZMod 2) : Sample A E ι → StopRecord A E ι :=
  point (Q X x y) (fun _ => none) 0 [] (observedBits q)

abbrev domain (q : ι → ZMod 2) : Set (Sample A E ι) :=
  alive (Q X x y) (fun _ => none) 0 [] (observedBits q)

abbrev stopLaw (q : ι → ZMod 2) : Measure (StopRecord A E ι) :=
  forcedLaw (Q X x y) (X.privateA.prod X.privateE) X.nonnegative X.le_one
    (fun _ => none) 0 [] (observedBits q)

/-- The original expert is still active. The other has already stopped
or the common submission is precisely the answer on the original input. -/
def supportSet : Set (StopRecord A E ι) :=
  {r | X.P.expertAbandons (X.M.mulVec x) r.1.2 [] = false ∧
    (X.P.expertAbandons (X.M.mulVec y) r.1.2 [] = true ∨ r.2.value = some (X.answer x 0))}

theorem support_measurable : MeasurableSet (supportSet X x y) :=
  ((X.measurable.abandon _ _ _).preimage measurable_fst.snd).inter
    (((X.measurable.abandon _ _ _).preimage measurable_fst.snd).union
      (answer_measurable (some (X.answer x 0))))

theorem view_measurable (q : ι → ZMod 2) : Measurable (view X x y q) :=
  point_measurable _ (first_measurable X.P _ _ X.measurable) _ _ _ _

theorem event_iff (z : Sample A E ι) : z ∈ E₀ X x ↔
    ∃ n o, X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) 0 n z.2
      (observedBits x) = some (.chosen (X.answer x 0) [] o) := by
  constructor
  · rintro ⟨n,H,o,he,hs⟩
    have h := congrArg List.length hs
    simp [signature] at h
    subst H
    exact ⟨n,o,he⟩
  · rintro ⟨n,o,he⟩
    exact ⟨n,[],o,he,rfl⟩

theorem project_E₀ (z : Sample A E ι) (hz : z ∈ E₀ X x) :
    z ∈ domain X x y x ∧ view X x y x z ∈ supportSet X x y ∧
      ∀ i, countAt i (view X x y x z).2.reads ≤ X.calls x 0 z i := by
  obtain ⟨n,o,he⟩ := (event_iff X x z).mp hz
  have ht := active X.P _ _ _ _ _ _ _ _ n he
  have hs := X.P.successTrace_eq (X.M.mulVec x) (X.answer x) 0 (observedBits x) z n [] o he
  cases hv : X.P.expertAbandons (X.M.mulVec y) z.1.2 [] with
  | true =>
    have hk := immediate X.P (X.M.mulVec x) (X.M.mulVec y) (observedBits x) z (Or.inr hv)
    unfold reach at hk
    simp [domain,alive,view,point,Q,hk,supportSet,ht,hv,countAt,tally]
  | false =>
    have hk := (original X.P (X.M.mulVec x) (X.M.mulVec y) (X.M.mulVec x)
      z.1.1 z.1.2 (X.answer x) (observedBits x) z.2 _ o ht hv ht).mpr ⟨n,he⟩
    unfold reach at hk
    simp [domain,alive,view,point,Q,hk,supportSet,ht,hv,Experiment.calls,Rules.successCalls,hs,successReads]

end Before

end
end PaperMath.Bridge
