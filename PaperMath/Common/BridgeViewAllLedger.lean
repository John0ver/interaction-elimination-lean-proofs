module

public import PaperMath.Common.BridgeViewAllIdentify

/-! Recover the full observation total exactly and the paid stage count from the actual ledger. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

namespace EndView

variable (d : Quantity) (C : X.Ledger) {w γ K : ℝ}

/-- Payment counts every transmitted symbol, while the conditional
indicator counts a stage only once. Observations are counted exactly. -/
def total (x : Word ι) (z : Sample A E ι) : ℝ :=
  match d with
  | .paid => C.paid x z
  | .queries => ∑ i, (C.queries x z i:ℝ)

theorem total_int (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (x : Word ι) :
    Integrable (total X d C x) X.μ := by
  cases d with
  | paid => exact C.paid_integrable hw.le hg hK x
  | queries => exact integrable_finsetSum _ fun i _ => C.queries_integrable hw hg.le hK x i

theorem charges_sum (x : Word ι) (z : Sample A E ι) (L : Public ι) (hl : endpoint C x z L) :
    (∑ i, paidOut X d i x z) ≤ total X d C x z ∧
    (d = .queries → (∑ i, paidOut X d i x z) = total X d C x z) ∧
    (∀ i, 0 ≤ paidOut X d i x z) := by
  have h (i) := paidOut_eq X d i x z C hl
  simp only [h]
  have h₀ := fun i => expense_nn X d i L (C.reads x z)
  refine ⟨?_,?_,h₀⟩
  · cases d with
    | paid =>
      simp only [total,← hl.1]
      exact bitStage_sum L
    | queries =>
      change (∑ j, (tally (X.blockMask j) (C.reads x z):ℝ)) ≤
        ∑ i, (countAt i (C.reads x z):ℝ)
      rw [← Nat.cast_sum,X.tally_partition,sum_queries]
  · intro hd
    subst d
    change (∑ j, (tally (X.blockMask j) (C.reads x z):ℝ)) =
      ∑ i, (countAt i (C.reads x z):ℝ)
    rw [← Nat.cast_sum,X.tally_partition,sum_queries]

theorem paidOut_measurable (i : Fin m) (x : Word ι) : Measurable (paidOut X d i x) :=
  Measurable.iSup (fun k =>
    stopped_measurable X x i.val k [] [] (test i.val (capped X d k i).g))

variable (hend : terminates X C) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)

include hend hw hg hK in
theorem paidOut_int (i : Fin m) (x : Word ι) : Integrable (paidOut X d i x) X.μ := by
  apply (total_int X d C hw hg hK x).mono' (paidOut_measurable X d i x).aestronglyMeasurable
  filter_upwards [hend x] with z hz
  obtain ⟨L,hl⟩ := hz
  obtain ⟨h,_,hn⟩ := charges_sum X d C x z L hl
  rw [Real.norm_of_nonneg (hn i)]
  exact (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans h

def rawTotal := ∑ i, ∑ x, prior x * ∫ z, paidOut X d i x z ∂X.μ

include hend hw hg hK in
theorem raw_compare :
    rawTotal X d ≤ (∑ x, prior x * ∫ z, total X d C x z ∂X.μ) ∧
    (d = .queries → rawTotal X d = ∑ x, prior x * ∫ z, total X d C x z ∂X.μ) := by
  have hi := paidOut_int X d C hend hw hg hK
  have he : rawTotal X d = ∑ x, prior x * ∫ z, ∑ i, paidOut X d i x z ∂X.μ := by
    rw [rawTotal,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [integral_finsetSum _ fun i _ => hi i x,Finset.mul_sum]
  rw [he]
  constructor
  · apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (prior_pos x).le
    apply integral_mono_ae (integrable_finsetSum _ fun i _ => hi i x) (total_int X d C hw hg hK x)
    filter_upwards [hend x] with z hz
    obtain ⟨L,hl⟩ := hz
    exact (charges_sum X d C x z L hl).1
  intro hd
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun a => prior x * a)
  apply integral_congr_ae
  filter_upwards [hend x] with z hz
  obtain ⟨L,hl⟩ := hz
  exact (charges_sum X d C x z L hl).2.1 hd

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
