module

public import PaperMath.Common.BridgeReportSplit

/-! H.7. Recover the Shannon series of the entire chronological word, accounting for the empty atom. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

open scoped Topology

theorem limit_rest : Tendsto (rest X) atTop (𝓝 (mass X [])) := by
  have hp : Tendsto (fun K : Archive => ∑ B ∈ K, mass X B) atTop (𝓝 (1:ℝ)) :=
    mass_sum X
  have h := (tendsto_const_nhds (x := (1:ℝ)) |>.sub hp).add
    (tendsto_const_nhds (x := mass X []))
  rw [sub_self,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop ({[]} : Archive)] with K hK
  exact (rest_eq X K (hK (Finset.mem_singleton_self []))).symm

def wordH : ℝ := ∑' B, content X B

theorem sum_content {d : ℝ} (hu : ∀ K, totalH X (clipped A m K) ≤ d) :
    Summable (content X) := by
  apply summable_of_sum_le (c := d + content X []) (content_nn X)
  intro K
  let J := insert [] K
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (s := K) (t := J)
    (Finset.subset_insert _ _) (fun B _ _ => content_nn X B))
  have hj := hu J
  rw [total_eq X J (Finset.mem_insert_self ..)] at hj
  linarith only [hj,Real.negMulLog_nonneg (rest_mem X J).1 (rest_mem X J).2]

theorem limit_word (hs : Summable (content X)) :
    Tendsto (fun K => totalH X (clipped A m K)) atTop (𝓝 (wordH X)) := by
  have ht : Tendsto (fun K : Archive => ∑ B ∈ K, content X B) atTop (𝓝 (wordH X)) :=
    hs.hasSum
  have hn : Tendsto (fun K => Real.negMulLog (rest X K)) atTop (𝓝 (content X [])) :=
    (Real.continuous_negMulLog.tendsto _).comp (limit_rest X)
  have h := hn.add (ht.sub (tendsto_const_nhds (x := content X [])))
  rw [add_comm,sub_add_cancel] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop ({[]} : Archive)] with K hK
  exact (total_eq X K (hK (Finset.mem_singleton_self []))).symm

end Report

end
end PaperMath.Bridge
