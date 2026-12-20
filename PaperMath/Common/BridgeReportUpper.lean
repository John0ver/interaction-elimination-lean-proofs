module

public import PaperMath.Common.BridgeReportLimit
public import PaperMath.Common.BridgeReportExhaust
public import PaperMath.Common.BridgeReportLength
public import PaperMath.Common.BridgeReportLower

/-! H.7–H.9 for arbitrary tape distributions and the actual untruncated countable record. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

theorem info_upper (hs : Summable (content X)) :
    info X ≤ finiteEntropy (Acquisition.report (failureLaw X)) / Real.log 2 +
      wordH X / Real.log 2 := by
  apply csSup_le (show (rates X).Nonempty from ⟨_,witness_mem X⟩)
  rintro _ ⟨n,S,rfl⟩
  apply (rate_le_frozen X S).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  exact le_of_tendsto_of_tendsto' (restricted_limit X S)
    (tendsto_const_nhds.add (limit_word X hs)) (restricted_bound X S)

variable (C : X.Ledger) (hend : terminates X C)
  {w γ M δ : ℝ} (hw : 0 < w) (hg : 0 < γ) (hM : C.Budget w γ M)

include hend hw hg hM in
theorem appendix_H7 :
    Summable (content X) ∧
    info X ≤ finiteEntropy (Acquisition.report (failureLaw X)) / Real.log 2 +
      wordH X / Real.log 2 ∧
    wordH X / Real.log 2 ≤ 2 * C.meanCount + 1 := by
  have hu := total_clip X C hend hw hg hM
  have hs := sum_content X hu
  refine ⟨hs,info_upper X hs,?_⟩
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  exact le_of_tendsto (limit_word X hs) (Eventually.of_forall hu)

include hend hw hg hM in
theorem appendix_H8 (hm : 1 ≤ m) (hd : 0 < δ) (he : δ ≤ 1/8) (hr : X.Reliable δ) :
    ((1-δ)*Fintype.card ι - 2*Acquisition.entropy δ - δ*Real.logb 2 m - 1)/2 ≤
      C.meanCount := by
  obtain ⟨_,hu,hc⟩ := appendix_H7 X C hend hw hg hM
  linarith only [hu,hc,appendix_H5 X hm hd he hr,entropy_flag X hm hr he]

include hend hw hg hM in
theorem count_bound (hm : 1 ≤ m) (hmR : m ≤ Fintype.card ι) (hR : 16 ≤ Fintype.card ι)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hr : X.Reliable δ) :
    (Fintype.card ι:ℝ)/4 ≤ C.meanCount := by
  obtain ⟨hl,hb⟩ := Acquisition.appendix_H9 hR hm hmR hd he
  linarith only [hl,hb,appendix_H8 X C hend hw hg hM hm hd he hr,
    Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

end Report

end
end PaperMath.Bridge
