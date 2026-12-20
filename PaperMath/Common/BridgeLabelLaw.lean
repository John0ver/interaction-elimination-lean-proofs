module

public import PaperMath.Common.BridgeLabelStop

/-! E.2. The common stopped record includes both original private variables. Its law is a probability measure. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels
open scoped _root_.PaperMath.Bridge.Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)
variable (j : Fin m) (q : ι → ZMod 2)

def joint : Experiment ι ρ A E m := { X with
  P := both X.P (X.M.mulVec x) (X.M.mulVec y)
  measurable := both_measurable X.P _ _ X.measurable
  localQueries := X.localQueries }

abbrev scan (n : ℕ) (z : Sample A E ι) :=
  ViewTest.Opening.EndView.stopped (joint X x y) z.1 q j.val n [] [] z.2

def record (z : Sample A E ι) : Dual.Card (A × E) ι :=
  (z.1,(Report.pick (scan X x y j q) none z).map fun p => ⟨p.1,p.2⟩)

theorem scan_measurable (n : ℕ) (B : Option (Dual.Log ι × Reads ι)) :
    MeasurableSet {z | scan X x y j q n z = B} := by
  have h := ViewTest.Opening.EndView.stopped_measurable (joint X x y) q j.val n [] []
    (fun u => if u = B then 1 else 0)
  simpa [Set.preimage,scan] using h (measurableSet_singleton (1:ℝ))

theorem record_measurable : Measurable (record X x y j q) := by
  have hf (d : Option (Note ι (Dual.Log ι))) :
      MeasurableSet {z | (record X x y j q z).2 = d} := by
    have eq : {z | (record X x y j q z).2 = d} =
        {z | Report.pick (scan X x y j q) none z = d.map (fun u => (u.value,u.reads))} := by
      ext z
      simp only [Set.mem_ofPred_eq,record]
      cases d with
      | none => simp
      | some v =>
        rcases v with ⟨H,o⟩
        cases Report.pick (scan X x y j q) none z with
        | none => simp
        | some p => rcases p with ⟨K,l⟩; simp
    rw [eq]
    exact Report.pick_measurable _ none (scan_measurable X x y j q) _
  have hlog : Measurable (fun z => (record X x y j q z).2) :=
    measurable_to_countable fun _ => hf _
  exact measurable_fst.prodMk hlog

theorem record_iff (z : Sample A E ι) (π : Dual.Log ι) (r : Reads ι) :
    (record X x y j q z).2 = some ⟨π,r⟩ ↔
      ∃ n, scan X x y j q n z = some (π,r) := by
  constructor
  · intro h
    by_contra hn
    have ha : Report.pick (scan X x y j q) none z ≠ some (π,r) := by
      rw [Report.pick]
      split
      · rename_i hp
        intro he
        obtain ⟨n,hn'⟩ := hp.choose_spec.exists
        exact hn ⟨n,hn'.trans he⟩
      · simp
    unfold record at h
    cases hp : Report.pick (scan X x y j q) none z with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨L,l⟩
      simp [hp] at h
      exact ha (by rw [hp,h.1,h.2])
  · rintro ⟨n,hn⟩
    have hs : Report.settles (scan X x y j q) z (some (π,r)) :=
      (eventually_ge_atTop n).mono fun l hl =>
        Path.stable _ _ _ _ _ _ _ _ _ _ _ _ hn hl
    simp [record,Report.pick_eq _ none _ _ hs]

abbrev stoppedLaw : Measure (Dual.Card (A × E) ι) :=
  X.μ.map (record X x y j q)

theorem probability : IsProbabilityMeasure (stoppedLaw X x y j q) := by
  constructor
  rw [stoppedLaw,Measure.map_apply (record_measurable X x y j q) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

theorem record_symmetry
    (he : ∀ e H, X.P.expertBit (X.M.mulVec x) e H = X.P.expertBit (X.M.mulVec y) e H) :
    record X x y j q = record X y x j q := by
  have ha : joint X x y = joint X y x := by
    unfold joint
    simp only [commute X.P _ _ he]
  have heq : scan X x y j q = scan X y x j q := by
    funext n z
    unfold scan
    rw [ha]
  funext z
  unfold record
  rw [heq]

end EqualLabels

end
end PaperMath.Bridge
