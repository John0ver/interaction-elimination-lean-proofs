module

public import PaperMath.Common.BridgeSingleMeans

/-! H.14–H.15. At a fixed opening, the increasing union of the finite pre-feedback submission events is the full emission event. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy 


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (v : Point A E ι m) (x : Word ι)

variable (b : BlockAnswer ι)

abbrev cut (k : ℕ) (w : Noise ι) : Result ι :=
  (X.P.actualTrace v.1.1.1 (X.M.mulVec x) v.1.1.2 (X.answer x) v.2.1.val k
    (q X v).1 (q X v).2).evaluate (observedBits x) w

def part (k : ℕ) : Set (Noise ι) := {w | ∃ K o, cut X v x k w = some (.chosen b K o)}
def emits : Set (Noise ι) := ⋃ k, part X v x b k

theorem part_measurable (k : ℕ) : MeasurableSet (part X v x b k) :=
  X.P.measurable_actualTrace_test (Ω := Noise ι) X.measurable
    (fun _ => v.1.1.1) (fun _ => v.1.1.2) measurable_const measurable_const
    (X.M.mulVec x) (X.answer x) v.2.1.val (observedBits x)
    (fun r => ∃ K o, r = some (.chosen b K o)) k (q X v).1 (q X v).2 id measurable_id

theorem emits_measurable : MeasurableSet (emits X v x b) :=
  MeasurableSet.iUnion (part_measurable X v x b)

theorem remains {k l : ℕ} {w : Noise ι} {K : Public ι} {o : Reads ι}
    (h : cut X v x k w = some (.chosen b K o)) (hl : k ≤ l) :
    cut X v x l w = some (.chosen b K o) :=
  X.P.chosen_stable _ _ _ _ _ _ _ hl _ _ _ _ _ _ _ h

theorem part_inc : Monotone (part X v x b) := by
  rintro k l h w ⟨K,o,he⟩
  exact ⟨K,o,remains X v x b he h⟩

theorem unique_reads {k l : ℕ} {w : Noise ι} {K K' : Public ι} {o o' : Reads ι}
    {a : BlockAnswer ι} (h : cut X v x k w = some (.chosen b K o))
    (h' : cut X v x l w = some (.chosen a K' o')) : b = a ∧ o = o' := by
  have he := (remains X v x b h (le_max_left k l)).symm.trans
    (remains X v x a h' (le_max_right k l))
  cases he
  exact ⟨rfl,rfl⟩

theorem emits_disjoint {a : BlockAnswer ι} (h : b ≠ a) :
    Disjoint (emits X v x b) (emits X v x a) := by
  apply Set.disjoint_left.mpr
  intro w hb ha
  obtain ⟨k,K,o,hk⟩ := Set.mem_iUnion.mp hb
  obtain ⟨l,K',o',hl⟩ := Set.mem_iUnion.mp ha
  exact h (unique_reads X v x b hk hl).1

open scoped Topology

theorem part_limit :
    Tendsto (fun k => X.noise.real (part X v x b k)) atTop
      (𝓝 (X.noise.real (emits X v x b))) := by
  exact (ENNReal.tendsto_toReal (measure_ne_top X.noise (emits X v x b))).comp
    (tendsto_measure_iUnion_atTop (part_inc X v x b))

theorem part_mass (k : ℕ) :
    fresh X v.1.1 x v.2.1.val k (q X v).1 (q X v).2 (correct b) =
      X.noise.real (part X v x b k) := by
  rw [fresh_eq,← integral_indicator_one (part_measurable X v x b k)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  change correct b (cut X v x k w) = _
  by_cases hw : w ∈ part X v x b k
  · rw [Set.indicator_of_mem hw]
    obtain ⟨K,o,he⟩ := hw
    rw [he]
    simp [correct]
  rw [Set.indicator_of_notMem hw]
  cases h : cut X v x k w with
  | none => rfl
  | some r =>
    cases r with
    | pending => rfl
    | chosen a K o =>
      have hn : a ≠ b := by intro he; exact hw ⟨K,o,by rwa [← he]⟩
      simp [correct,hn]

abbrev target := X.answer x v.2.1.val
abbrev wins := X.noise.real (emits X v x (target X v x))

theorem prob_limit : Tendsto (prob X v x) atTop (𝓝 (wins X v x)) := by
  refine (part_limit X v x (target X v x)).congr' ?_
  exact Eventually.of_forall fun k => (part_mass X v x (target X v x) k).symm

theorem wrong_mass (h : b ≠ target X v x) :
    X.noise.real (emits X v x b) ≤ 1 - wins X v x := by
  rw [le_sub_iff_add_le]
  unfold wins
  rw [← measureReal_union (emits_disjoint X v x b h) (emits_measurable X v x _)]
  exact (measureReal_mono (μ := X.noise) (Set.subset_univ _)).trans_eq (by simp)
end Single

end
end PaperMath.Bridge
