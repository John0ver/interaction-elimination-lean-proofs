module

public import PaperMath.Common.BridgeDualFinite

/-! B.37. The stopped record contains the agent tape, the paid public history and the observed responses. No expert tape or state is included. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

scoped instance history_symbol {β : Type*} [Countable β] : Countable (PublicEvent β) := by
  let f : PublicEvent β → (Bool × Bool) ⊕ β
    | .paid .agent b => .inl (false,b)
    | .paid .expert b => .inl (true,b)
    | .submitted b => .inr b
  apply Function.Injective.countable (f := f)
  intro a c h
  cases a with
  | paid s b =>
    cases c with
    | paid t d => cases s <;> cases t <;> simp [f] at h ⊢ <;> assumption
    | submitted d => cases s <;> simp [f] at h
  | submitted b =>
    cases c with
    | paid t d => cases t <;> simp [f] at h
    | submitted d => simpa [f] using h

abbrev Log (ι : Type*) := History (BlockAnswer ι)
abbrev Card (A ι : Type*) := A × Option (Note ι (Log ι))

variable (e : E) (j : Fin m) (q : ι → ZMod 2)

def joint : Experiment ι ρ A E m := { X with
  P := pair X.P (X.M.mulVec x) (X.M.mulVec y) e
  measurable := pair_measurable X.P _ _ e X.measurable
  localQueries := X.localQueries }

abbrev scan (n : ℕ) (z : Sample A E ι) :=
  ViewTest.Opening.EndView.stopped (joint X x y e) z.1 q j.val n [] [] z.2

def record (z : Sample A E ι) : Card A ι :=
  (z.1.1,(Report.pick (scan X x y e j q) none z).map fun p => ⟨p.1,p.2⟩)

theorem scan_measurable (n : ℕ) (B : Option (Log ι × Reads ι)) :
    MeasurableSet {z | scan X x y e j q n z = B} := by
  have h := ViewTest.Opening.EndView.stopped_measurable (joint X x y e) q j.val n [] []
    (fun u => if u = B then 1 else 0)
  simpa [Set.preimage,scan] using h (measurableSet_singleton (1:ℝ))

theorem record_measurable : Measurable (record X x y e j q) := by
  have hf (d : Option (Note ι (Log ι))) :
      MeasurableSet {z | (record X x y e j q z).2 = d} := by
    have eq : {z | (record X x y e j q z).2 = d} =
        {z | Report.pick (scan X x y e j q) none z = d.map (fun u => (u.value,u.reads))} := by
      ext z
      simp only [Set.mem_ofPred_eq,record]
      cases d with
      | none => simp
      | some v =>
        rcases v with ⟨H,o⟩
        cases Report.pick (scan X x y e j q) none z with
        | none => simp
        | some p => rcases p with ⟨K,l⟩; simp
    rw [eq]
    exact Report.pick_measurable _ none (scan_measurable X x y e j q) _
  have hlog : Measurable (fun z => (record X x y e j q z).2) :=
    measurable_to_countable fun _ => hf _
  exact measurable_fst.fst.prodMk hlog

theorem record_iff (z : Sample A E ι) (π : Log ι) (r : Reads ι) :
    (record X x y e j q z).2 = some ⟨π,r⟩ ↔
      ∃ n, scan X x y e j q n z = some (π,r) := by
  constructor
  · intro h
    by_contra hn
    have ha : Report.pick (scan X x y e j q) none z ≠ some (π,r) := by
      rw [Report.pick]
      split
      · rename_i hp
        intro he
        obtain ⟨n,hn'⟩ := hp.choose_spec.exists
        exact hn ⟨n,hn'.trans he⟩
      · simp
    unfold record at h
    cases hp : Report.pick (scan X x y e j q) none z with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨L,l⟩
      simp [hp] at h
      exact ha (by rw [hp,h.1,h.2])
  · rintro ⟨n,hn⟩
    have hs : Report.settles (scan X x y e j q) z (some (π,r)) :=
      (eventually_ge_atTop n).mono fun l hl =>
        Path.stable _ _ _ _ _ _ _ _ _ _ _ _ hn hl
    simp [record,Report.pick_eq _ none _ _ hs]

end Dual

end
end PaperMath.Bridge
