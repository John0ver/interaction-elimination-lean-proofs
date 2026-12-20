module

public import PaperMath.Common.BridgeSingleEvents

/-! H.14. The limiting failure probability and mean at a reached stage split exactly into the two conditional quantities. -/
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

open scoped Topology
def lossAt := 1 - wins X v x
def meanAt := ⨆ k, countMean X v x k

theorem loss_nonneg : 0 ≤ lossAt X v x := by
  apply sub_nonneg.mpr
  exact (measureReal_mono (μ := X.noise) (Set.subset_univ _)).trans_eq (by simp)

variable (i : ι) (hM : X.M = 0) (hs : Function.Bijective X.stage)
  (hi : X.stage i = v.2.1) (hb : ∀ j, stageWidth X.stage j ≤ 4)
  (hf : BddAbove (Set.range fun k => level X .queries k v))

include hM hs hi

theorem error_pair :
    (realized X hb v).error = (lossAt X v x + lossAt X v (changeBit i x))/2 := by
  have ht := tendsto_atTop_ciSup (effect_mono X (hit X) v) (effect_bdd X (hit X) v)
  have ht' := ((prob_limit X v x).add (prob_limit X v (changeBit i x))).div_const 2
  have he := tendsto_nhds_unique ht (ht'.congr' (Eventually.of_forall
    (fun k => (prob_pair X v x i hM hs hi k).symm)))
  rw [error_eq,he]
  unfold lossAt
  ring

theorem appendix_H14 (h : (realized X hb v).error ≤ 1/4) :
    1/2 ≤ 1 - 2*(realized X hb v).error ∧
    1 - 2*(realized X hb v).error ≤ wins X v x ∧
    lossAt X v (changeBit i x) ≤ 2*(realized X hb v).error := by
  have H := Reached.appendix_H14 (loss_nonneg X v x) (loss_nonneg X v (changeBit i x))
    (error_pair X v x i hM hs hi hb) h
  simpa only [lossAt,sub_sub_cancel] using H

include hf

theorem count_finite : BddAbove (Set.range (countMean X v x)) := by
  refine ⟨2*expected X .queries v, ?_⟩
  rintro _ ⟨k,rfl⟩
  have h : level X .queries k v ≤ expected X .queries v := le_ciSup hf k
  rw [count_pair X v x i hM hs hi k] at h
  linarith only [h,count_nn X v (changeBit i x) k]

theorem count_limit :
    Tendsto (countMean X v x) atTop (𝓝 (meanAt X v x)) :=
  tendsto_atTop_ciSup (count_inc X v x) (count_finite X v x i hM hs hi hf)

theorem mean_nonneg : 0 ≤ meanAt X v x :=
  (count_nn X v x 0).trans (le_ciSup (count_finite X v x i hM hs hi hf) 0)

theorem mean_pair :
    expected X .queries v = (meanAt X v x + meanAt X v (changeBit i x))/2 := by
  have ht := tendsto_atTop_ciSup (level_mono X .queries v) hf
  have ht' := ((count_limit X v x i hM hs hi hf).add
    (count_limit X v (changeBit i x) i hM hs hi hf)).div_const 2
  exact tendsto_nhds_unique ht (ht'.congr' (Eventually.of_forall
    (fun k => (count_pair X v x i hM hs hi k).symm)))
end Single

end
end PaperMath.Bridge
