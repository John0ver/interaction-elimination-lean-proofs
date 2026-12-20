module

public import PaperMath.Common.BridgeSingleCount

/-! H.15. The discount integral on finite pre-feedback events and its limit. -/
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

abbrev keepSuccess :=
  Transcript.Protocol.retained (ι := ι) (X.blockMask v.2.1) (fun _ => True) (target X v x)

theorem undiscounted (a : BlockAnswer ι) :
    Transcript.Protocol.retained (ι := ι) (fun _ => false) (fun _ => True) a = correct a := by
  funext r
  cases r with
  | none => rfl
  | some r =>
    cases r with
    | pending => rfl
    | chosen u K o =>
      simp [Transcript.Protocol.retained,correct,tally]

theorem weight_eq (k : ℕ) :
    fresh X v.1.1 x v.2.1.val k (q X v).1 (q X v).2 (keepSuccess X v x) =
      ∫ w in Aₖ X v x k, (1/7:ℝ) ^ N X v x w ∂X.noise := by
  rw [fresh_eq,← integral_indicator (part_measurable X v x (target X v x) k)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  change keepSuccess X v x (cut X v x k w) = _
  by_cases hw : w ∈ Aₖ X v x k
  · rw [Set.indicator_of_mem hw]
    obtain ⟨K,o,he⟩ := hw
    rw [he,N_eq X v x he]
    simp [keepSuccess,Transcript.Protocol.retained]
  rw [Set.indicator_of_notMem hw]
  cases h : cut X v x k w with
  | none => rfl
  | some r =>
    cases r with
    | pending => rfl
    | chosen a K o =>
      have hn : a ≠ target X v x := by intro he; exact hw ⟨K,o,by rwa [← he]⟩
      simp [keepSuccess,Transcript.Protocol.retained,hn]

theorem weight_limit :
    Tendsto (fun k => ∫ w in Aₖ X v x k, (1/7:ℝ) ^ N X v x w ∂X.noise) atTop
      (𝓝 (∫ w in A₀ X v x, (1/7:ℝ) ^ N X v x w ∂X.noise)) := by
  unfold Aₖ A₀
  simp_rw [← integral_indicator (part_measurable X v x (target X v x) _),
    ← integral_indicator (emits_measurable X v x (target X v x))]
  have hi := count_integrable (μ := X.noise) (N_measurable X v x)
  apply tendsto_integral_of_dominated_convergence (fun w => (1/7:ℝ)^N X v x w)
    (fun k => (hi.indicator (part_measurable X v x _ k)).aestronglyMeasurable) hi
  · intro k
    apply Eventually.of_forall
    intro w
    simp only [Set.indicator]
    split
    · exact (Real.norm_of_nonneg (by positivity)).le
    · rw [norm_zero]; positivity
  apply Eventually.of_forall
  intro w
  apply tendsto_const_nhds.congr'
  by_cases hw : w ∈ A₀ X v x
  · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
    filter_upwards [eventually_ge_atTop k] with l hl
    rw [Set.indicator_of_mem hw,Set.indicator_of_mem (part_inc X v x _ hl hk)]
  apply Eventually.of_forall
  intro k
  have hn : w ∉ Aₖ X v x k := fun h => hw (Set.mem_iUnion.mpr ⟨k,h⟩)
  dsimp only
  unfold Aₖ at hn
  rw [Set.indicator_of_notMem hw,Set.indicator_of_notMem hn]
end Single

end
end PaperMath.Bridge
