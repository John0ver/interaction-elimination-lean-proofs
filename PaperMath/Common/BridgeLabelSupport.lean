module

public import PaperMath.Common.BridgeLabelLaw
public import PaperMath.Common.BridgeLabelSegment

/-! E.2. The measurable support of the successful projection in one world excludes success in the other. -/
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

def supported : Set (Dual.Card (A × E) ι) :=
  {r | ∃ H o, r.2 = some ⟨H,o⟩ ∧
    X.P.expertAbandons (X.M.mulVec x) r.1.2 H = false ∧
    (X.P.expertAbandons (X.M.mulVec y) r.1.2 H = true ∨
      X.P.agent r.1.1 H o = .submit (X.answer x j.val))}

theorem support_measurable : MeasurableSet (supported X x y j) := by
  have he : supported X x y j =
      ⋃ H, ⋃ o, {r : Dual.Card (A × E) ι | r.2 = some ⟨H,o⟩} ∩
        ({r | X.P.expertAbandons (X.M.mulVec x) r.1.2 H = false} ∩
          ({r | X.P.expertAbandons (X.M.mulVec y) r.1.2 H = true} ∪
          {r | X.P.agent r.1.1 H o = .submit (X.answer x j.val)})) := by
    ext r
    simp only [supported,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_union]
  rw [he]
  exact MeasurableSet.iUnion fun H => MeasurableSet.iUnion fun o =>
    ((measurableSet_singleton _).preimage measurable_snd).inter
      (((X.measurable.abandon _ _ _).preimage measurable_fst.snd).inter
        (((X.measurable.abandon _ _ _).preimage measurable_fst.snd).union
          ((X.measurable.action _ _ _).preimage measurable_fst.fst)))

theorem projections (z : Sample A E ι) (hz : z ∈ X.G x j.val) :
    record X x y j x z ∈ supported X x y j := by
  obtain ⟨n,H,o,hn,_⟩ := X.P.successTrace_witness _ _ _ _ z hz
  obtain ⟨L,s,hstop,_,ha,hb⟩ := success_prefix X.P z.1.1 (X.M.mulVec x) z.1.2
    (X.answer x) j.val n [] [] (observedBits x) z.2 (X.M.mulVec y) hn
  exact ⟨L,s,(record_iff X x y j x z L s).mpr ⟨n,hstop⟩,ha,hb⟩

theorem excludes
    (he : ∀ e H, X.P.expertBit (X.M.mulVec x) e H = X.P.expertBit (X.M.mulVec y) e H)
    (hd : X.answer x j.val ≠ X.answer y j.val)
    (z : Sample A E ι) (hz : record X x y j y z ∈ supported X x y j) :
    z ∉ X.G y (m-1) := by
  intro hy
  have hyj := X.P.success_subset_earlier _ _ (m-1) j.val (by omega) _ hy
  rw [record_symmetry X x y j y he] at hz
  obtain ⟨H,o,hs,hx,h⟩ := hz
  obtain ⟨L,r,ht,hy',h'⟩ := projections X y x j z hyj
  have hh := hs.symm.trans ht
  simp only [Option.some.injEq,Note.mk.injEq] at hh
  obtain ⟨rfl,rfl⟩ := hh
  rcases h with h|h
  · simp [hy'] at h
  rcases h' with h'|h'
  · simp [hx] at h'
  exact hd (AgentAction.submit.inj (h.symm.trans h'))

end EqualLabels

end
end PaperMath.Bridge
