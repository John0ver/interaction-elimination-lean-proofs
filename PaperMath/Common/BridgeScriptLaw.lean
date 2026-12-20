module

public import PaperMath.Common.BridgeScriptPaths
public import PaperMath.Common.BridgeScriptSeparation

/-! B.13. Factorization as an equality of subprobability measures, valid for arbitrary measurable sets of retained records. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
  (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
  (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
  {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

open TranscriptNoise

abbrev base : Measure (A × Stream ι) :=
  μA.prod (streamLaw (vectorWeight p) (vectorWeight_nonneg hp hp') (vectorWeight_sum p))

variable (u : ℕ → β) (j : ℕ) (π : History β) (x : ι → Bool)

/-- The prefix law of the agent. It has no expert tape argument. -/
def forcedLaw : Measure (Record A ι β) :=
  ((base μA hp hp').restrict (alive P u j π x)).map (point P u j π x)

instance : IsFiniteMeasure (forcedLaw P μA hp hp' u j π x) := by
  unfold forcedLaw
  infer_instance

def compatible (t : T) := {e | P.Compatible t e [] π}

def paired (t : T) : Set (Sample A E ι) :=
  {z | z.1.2 ∈ compatible P π t ∧ (z.1.1,z.2) ∈ alive P u j π x}

def joint (S : Set (Sample A E ι)) : Measure (Record A ι β) :=
  ((law μA μE hp hp').restrict S).map (readout P u j π x)

instance (S : Set (Sample A E ι)) :
    IsFiniteMeasure (joint P μA μE hp hp' u j π x S) := by
  unfold joint
  infer_instance

include hm

omit [Fintype ι] [Countable β] in
theorem compatible_meas (t : T) : MeasurableSet (compatible P π t) :=
  P.measurableSet_compatible hm t [] π

theorem paired_meas (t : T) : MeasurableSet (paired P u j π x t) :=
  ((compatible_meas P hm π t).preimage (measurable_fst.snd : Measurable
    (fun z : Sample A E ι => z.1.2))).inter
    ((alive_measurable P hm u j π x).preimage (measurable_fst.fst.prodMk measurable_snd))

theorem forced_le_one : forcedLaw P μA hp hp' u j π x Set.univ ≤ 1 := by
  rw [forcedLaw,Measure.map_apply (point_measurable P hm u j π x) MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ

omit [IsProbabilityMeasure μA] [IsProbabilityMeasure μE] in
theorem joint_mass (S : Set (Sample A E ι)) :
    joint P μA μE hp hp' u j π x S Set.univ = law μA μE hp hp' S := by
  rw [joint,Measure.map_apply (readout_measurable P hm u j π x) MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]

theorem appendix_B13 (t : T) :
    joint P μA μE hp hp' u j π x (paired P u j π x t) =
      μE (compatible P π t) • forcedLaw P μA hp hp' u j π x := by
  ext S hs
  rw [joint,Measure.map_apply (readout_measurable P hm u j π x) hs,
    Measure.restrict_apply ((readout_measurable P hm u j π x) hs),
    Measure.smul_apply,smul_eq_mul,forcedLaw,Measure.map_apply (point_measurable P hm u j π x) hs,
    Measure.restrict_apply ((point_measurable P hm u j π x) hs)]
  let D := point P u j π x ⁻¹' S ∩ alive P u j π x
  have he : readout P u j π x ⁻¹' S ∩ paired P u j π x t =
      {z : Sample A E ι | z.1.2 ∈ compatible P π t ∧ (z.1.1,z.2) ∈ D} := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_preimage,readout,paired,Set.mem_ofPred_eq,D]
    tauto
  rw [he]
  exact rectangle μA μE _ (compatible_meas P hm π t)
    (((point_measurable P hm u j π x) hs).inter (alive_measurable P hm u j π x))

end ScriptLaw

end
end PaperMath.Bridge
