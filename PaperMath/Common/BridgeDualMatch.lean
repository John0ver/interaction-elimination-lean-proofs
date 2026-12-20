module

public import PaperMath.Common.BridgeDualSupport
public import PaperMath.Common.BridgeDualSelected

/-! B.37. Identification of the stopped event with the retained decision in the forced law. It holds separately under each noise law. -/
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

abbrev selection (z : Sample A E ι) :=
  chosen X.P (X.answer x) j.val π (observedBits q) (z.1.1,z.2)
abbrev proposal (z : Sample A E ι) :=
  readout X.P (X.answer x) j.val π (observedBits q) z
abbrev present (z : Sample A E ι) :=
  (z.1.1,z.2) ∈ alive X.P (X.answer x) j.val π (observedBits q)

variable (hj : completed π = j.val)
  (hs : safe X.P (X.M.mulVec x) (X.M.mulVec y) e π)
  (hp : ∀ k, k < j.val → X.answer x k = X.answer q k)

include hj hs hp in
theorem submission_iff (z : Sample A E ι) (o : Reads ι) :
    selection X x j π q z = some ⟨X.answer x j.val,o⟩ ↔
      (record X x y e j q z).2 = some ⟨π,o⟩ ∧
      X.P.agent z.1.1 π o = .submit (X.answer x j.val) := by
  rw [record_iff]
  exact selected X.P (X.M.mulVec x) (X.M.mulVec y) e z.1.1 (X.M.mulVec q)
    z.1.2 (X.answer x) (X.answer q) j.val (observedBits q) z.2
    (X.answer x j.val) π o hj hs hp

theorem selection_eq (z : Sample A E ι) (ha : present X x j π q z) :
    selection X x j π q z = some (proposal X x j π q z).2 := by
  unfold proposal readout point selection
  cases h : chosen X.P (X.answer x) j.val π (observedBits q) (z.1.1,z.2) with
  | none => exact (ha h).elim
  | some r => rfl

include hj hs hp in
theorem characterize (z : Sample A E ι) :
    record X x y e j q z ∈ supportSet X x j π ↔
      present X x j π q z ∧ (proposal X x j π q z).2.value = X.answer x j.val := by
  constructor
  · rintro ⟨o,ho,ha⟩
    have h := (submission_iff X x y e j π q hj hs hp z o).mpr ⟨ho,ha⟩
    unfold selection at h
    simp [present,alive,proposal,readout,point,h]
  · rintro ⟨ha,hv⟩
    have hk : (proposal X x j π q z).2 =
        ⟨X.answer x j.val,(proposal X x j π q z).2.reads⟩ := by rw [← hv]
    exact ⟨_,(submission_iff X x y e j π q hj hs hp z _).mp
      ((selection_eq X x j π q z ha).trans (congrArg some hk))⟩

include hj hs hp in
theorem record_eq (z : Sample A E ι)
    (ha : present X x j π q z) (hv : (proposal X x j π q z).2.value = X.answer x j.val) :
    record X x y e j q z = embed π (proposal X x j π q z) := by
  have hk : (proposal X x j π q z).2 =
      ⟨X.answer x j.val,(proposal X x j π q z).2.reads⟩ := by rw [← hv]
  have h := (submission_iff X x y e j π q hj hs hp z _).mp
    ((selection_eq X x j π q z ha).trans (congrArg some hk))
  exact Prod.ext rfl h.1

end Dual

end
end PaperMath.Bridge
