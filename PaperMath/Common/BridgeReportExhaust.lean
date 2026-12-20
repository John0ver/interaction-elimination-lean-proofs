module

public import PaperMath.Common.BridgeReportAverage
public import PaperMath.Common.BridgeReportClip

/-! H.7. Exhaust the countable records for every input at once. The restriction tends to full mass on every realization. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

def fits (K : Archive) : Set (Sample A E ι) := {z | ∀ x, diary X x z ∈ K}

theorem fits_measurable (K : Archive) : MeasurableSet (fits X K) := by
  have he : fits X K = ⋂ x, ⋃ B : ↥K, {z | diary X x z = B.val} := by
    ext z
    simp [fits]
  rw [he]
  exact MeasurableSet.iInter fun x => MeasurableSet.iUnion fun B =>
    diary_measurable X x B.val

theorem fits_eventually (z : Sample A E ι) : ∀ᶠ K in atTop, z ∈ fits X K := by
  filter_upwards [eventually_ge_atTop (Finset.univ.image fun x => diary X x z)]
    with K hK
  exact fun x => hK (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

variable {U : Type*} [Fintype U] (S : Statistic A m U)

theorem restricted_limit :
    Tendsto (fun K => ∫ z, (fits X K).indicator (rowH X S) z ∂X.μ)
      atTop (nhds (∫ z, rowH X S z ∂X.μ)) := by
  have hi := (rowH_integral X S).1
  apply tendsto_integral_filter_of_dominated_convergence (rowH X S)
  · exact Eventually.of_forall fun K =>
      (hi.indicator (fits_measurable X K)).aestronglyMeasurable
  · refine Eventually.of_forall fun K => Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ fits X K
    · simp [hz,Real.norm_eq_abs,abs_of_nonneg (rowH_nn X S z)]
    · simpa [hz] using rowH_nn X S z
  · exact hi
  · exact Eventually.of_forall fun z => tendsto_nhds_of_eventually_eq
      ((fits_eventually X z).mono fun _ hz => Set.indicator_of_mem hz _)

theorem restricted_row (K : Archive) (z : Sample A E ι) :
    (fits X K).indicator (rowH X S) z ≤
      rowH X (signal A m) z + rowH X (clipped A m K) z := by
  by_cases hz : z ∈ fits X K
  · rw [Set.indicator_of_mem hz]
    let f := fun x => flag X x z
    let g := fun x => keep K (diary X x z)
    have hp (x : Word ι) := (prior_pos x).le
    apply le_trans _ (entropy_subadd hp prior_sum f g)
    apply entropy_coarse hp
    intro x y h
    have hj : flag X x z = flag X y z := (Prod.mk.inj h).1
    have hb := congrArg Subtype.val (Prod.mk.inj h).2
    unfold g at hb
    rw [keep_mem K (hz x),keep_mem K (hz y)] at hb
    simp only [observe,hj,hb]
  rw [Set.indicator_of_notMem hz]
  exact add_nonneg (rowH_nn _ _ _) (rowH_nn _ _ _)

theorem restricted_bound (K : Archive) :
    (∫ z, (fits X K).indicator (rowH X S) z ∂X.μ) ≤
      finiteEntropy (Acquisition.report (failureLaw X)) + totalH X (clipped A m K) := by
  have hi := (rowH_integral X (signal A m)).1
  have hj := (rowH_integral X (clipped A m K)).1
  have h := integral_mono ((rowH_integral X S).1.indicator (fits_measurable X K))
    (hi.add hj) (restricted_row X S K)
  apply h.trans
  rw [← signal_total]
  change (∫ z, rowH X (signal A m) z + rowH X (clipped A m K) z ∂X.μ) ≤ _
  rw [integral_add hi hj]
  exact add_le_add (frozen_le_total _ _) (frozen_le_total _ _)

end Report

end
end PaperMath.Bridge
