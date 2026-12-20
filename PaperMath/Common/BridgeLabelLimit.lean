module

public import PaperMath.Common.BridgeLabelLaw
public import PaperMath.Common.BridgeLabelHorizon

/-! E.2. Almost sure stabilization of the common stopped record and dominated convergence of bounded expectations. -/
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
variable (j : Fin m) (q : ι → ZMod 2)

def prefixRecord (n : ℕ) (z : Sample A E ι) : Space A E ι :=
  (z.1,(scan X x y j q n z).map fun u => ⟨u.1,u.2⟩)

theorem prefix_measurable (n : ℕ) : Measurable (prefixRecord X x y j q n) := by
  have hf (d : Option (Note ι (Dual.Log ι))) :
      MeasurableSet {z | (prefixRecord X x y j q n z).2 = d} := by
    have eq : {z | (prefixRecord X x y j q n z).2 = d} =
        {z | scan X x y j q n z = d.map (fun u => (u.value,u.reads))} := by
      ext z
      simp only [Set.mem_ofPred_eq,prefixRecord]
      cases d with
      | none => simp
      | some v =>
        rcases v with ⟨H,o⟩
        cases scan X x y j q n z with
        | none => simp
        | some p => rcases p with ⟨K,l⟩; simp
    rw [eq]
    exact scan_measurable X x y j q n _
  have hlog : Measurable (fun z => (prefixRecord X x y j q n z).2) :=
    measurable_to_countable fun _ => hf _
  exact measurable_fst.prodMk hlog

theorem settled (z : Sample A E ι) :
    ∀ᶠ n in atTop, prefixRecord X x y j q n z = record X x y j q z := by
  cases h : (record X x y j q z).2 with
  | none =>
    refine Eventually.of_forall fun n => Prod.ext rfl ?_
    rw [h]
    unfold prefixRecord
    cases hu : scan X x y j q n z with
    | none => rfl
    | some p =>
      rcases p with ⟨K,l⟩
      have he := (record_iff X x y j q z K l).mpr ⟨n,hu⟩
      simp [he] at h
  | some p =>
    rcases p with ⟨K,l⟩
    obtain ⟨n,hn⟩ := (record_iff X x y j q z K l).mp h
    filter_upwards [eventually_ge_atTop n] with k hk
    have ht : scan X x y j q k z = some (K,l) :=
      Path.stable _ _ _ _ _ _ _ _ _ _ _ _ hn hk
    exact Prod.ext rfl (by simp only [prefixRecord,ht,Option.map_some,h])

theorem prefix_limit (f : Space A E ι → ℝ) (hf : Measurable f)
    (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    Tendsto (fun n => ∫ z, f (prefixRecord X x y j q n z) ∂X.μ) atTop
      (nhds (∫ r, f r ∂stoppedLaw X x y j q)) := by
  rw [stoppedLaw,integral_map (record_measurable X x y j q).aemeasurable
    hf.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => (hf.comp (prefix_measurable X x y j q n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]
      exact (hb _).2
  · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    exact (settled X x y j q z).mono fun n hn => congrArg f hn.symm

end EqualLabels

end
end PaperMath.Bridge
