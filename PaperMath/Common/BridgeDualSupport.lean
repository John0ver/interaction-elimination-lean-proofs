module

public import PaperMath.Common.BridgeDualView
public import PaperMath.Common.BridgeDualCommon
public import PaperMath.Common.BridgeClasses

/-! B.37. Almost sure finiteness and measurability of the stopped submission event on the agent's record alone. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

variable (e : E) (j : Fin m) (π : Log ι) (q : ι → ZMod 2)

abbrev stopLaw : Measure (Card A ι) := X.μ.map (record X x y e j q)

theorem normalized : IsProbabilityMeasure (stopLaw X x y e j q) := by
  constructor
  rw [stopLaw,Measure.map_apply (record_measurable X x y e j q) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

theorem finite_record [Subsingleton E] (C : X.Ledger)
    (hend : ∀ a, ∀ᵐ z ∂X.μ, ∃ H, endpoint C a z H) (hq : q = x ∨ q = y) :
    ∀ᵐ z ∂X.μ, ∃ H o, (record X x y e j q z).2 = some ⟨H,o⟩ := by
  filter_upwards [hend q] with z hz
  obtain ⟨K,_,n,hn⟩ := hz
  have ht := termination X.P (X.M.mulVec x) (X.M.mulVec y) z.1.2 z.1.1
    (X.M.mulVec q) (X.answer q) (observedBits q) z.2 j.val (m-1) n [] []
    (hq.imp (congrArg X.M.mulVec) (congrArg X.M.mulVec)) (by omega) (by simp [completed]) hn
  obtain ⟨⟨H,o⟩,ho⟩ := ht
  rw [Subsingleton.elim e z.1.2]
  exact ⟨H,o,(record_iff _ _ _ _ _ _ _ _ _).mpr ⟨n,ho⟩⟩

abbrev Intent (A ι : Type*) := Record A ι (BlockAnswer ι)

def embed (v : Intent A ι) : Card A ι := (v.1,some ⟨π,v.2.reads⟩)

theorem embed_measurable : Measurable (embed (A := A) π) :=
  measurable_fst.prodMk ((measurable_of_countable (fun v : Note ι (BlockAnswer ι) =>
    (some ⟨π,v.reads⟩ : Option (Note ι (Log ι))))).comp measurable_snd)

def supportSet : Set (Card A ι) := {v | ∃ o, v.2 = some ⟨π,o⟩ ∧
  X.P.agent v.1 π o = .submit (X.answer x j.val)}

theorem support_measurable : MeasurableSet (supportSet X x j π) := by
  have he : supportSet X x j π =
      ⋃ o, {v : Card A ι | v.2 = some ⟨π,o⟩} ∩
        {v : Card A ι | X.P.agent v.1 π o = .submit (X.answer x j.val)} := by
    ext v
    simp only [supportSet,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
  rw [he]
  exact MeasurableSet.iUnion fun o =>
    ((measurableSet_singleton _).preimage measurable_snd).inter
      ((X.measurable.action _ _ _).preimage measurable_fst)

end Dual

end
end PaperMath.Bridge
