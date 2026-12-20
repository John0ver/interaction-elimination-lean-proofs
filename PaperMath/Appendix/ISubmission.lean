module

public import PaperMath.Appendix.I1
public import PaperMath.Common.UninformedFailure
public import PaperMath.Common.UninformedLimit

/-! I.2. The actual probability under the flipped world of the same pre-feedback submission occurs between the risk and the discounted expectation. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.OneBlock
noncomputable section
open scoped Classical
open MeasureTheory Transcript Transcript.Protocol
variable {ι ρ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E 1)

/-- Under truth y, stop at the chosen complete answer a before feedback. -/
def reports (y : ι → ZMod 2) (a : BlockAnswer ι) :=
  X.P.eventualEvent (X.M.mulVec y) (X.answer y) 0 (observedBits y) (some (.chosen a))

theorem reports_measurable (y : ι → ZMod 2) (a : BlockAnswer ι) :
    MeasurableSet (reports X y a) :=
  X.P.measurableSet_eventualEvent X.measurable _ _ _ _ _

theorem reports_eq (x y : ι → ZMod 2) (h : X.M.mulVec x = X.M.mulVec y) :
    reports X y (X.answer x 0) = X.alternate x y 0 := by
  ext z
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,(X.outcome_eq x y h 0 (by intro k hk; omega) z n).trans hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,(X.outcome_eq x y h 0 (by intro k hk; omega) z n).symm.trans hn⟩

variable {S : Finset ι} {δ : ℝ} (hS : ReadsOnly X.M S) (x : ι → ZMod 2)
  (i : ι) (hi : i ∉ S)

include hS hi in
theorem equal_record : X.M.mulVec x = X.M.mulVec (changeBit i x) :=
  hS x _ (fun k hk => change_other x i k (by rintro rfl; exact hi hk))

include hS hi

theorem wrong (hr : X.Reliable δ) :
    X.μ.real (reports X (changeBit i x) (X.answer x 0)) ≤ δ := by
  let y := changeBit i x
  have he := equal_record X hS x i hi
  have hd : X.answer x 0 ≠ X.answer y 0 := by
    intro h
    exact change_self x i ((blockAnswer_eq_iff X.stage X.u x y 0).mp h i (by omega))
  rw [reports_eq X x _ he]
  refine le_trans (measureReal_mono ?_) (hr y)
  intro z hz
  exact (X.first_wrong x y 0 he (by intro k hk; simp at hk) hd hz).1

theorem same_submission :
    (∫ z in X.G x 0, (1/7:ℝ)^X.calls x 0 z i ∂X.μ) ≤
      X.μ.real (reports X (changeBit i x) (X.answer x 0)) := by
  let y := changeBit i x
  have hc (a) (h : observedBits x a ≠ observedBits y a) : decide (a = i) = true :=
    decide_eq_true (Classical.byContradiction fun hn =>
      h ((observedBits_eq_iff x y a).mpr (change_other x i a hn)))
  rw [reports_eq X x _ (equal_record X hS x i hi)]
  have hh := X.P.stopped_choice X.privateA X.privateE X.nonnegative X.le_one X.measurable
    (X.M.mulVec x) (X.answer x) 0 (observedBits x) (observedBits y)
    (fun a => decide (a = i)) hc X.low X.high
  simp only [decide_eq_true_eq,Finset.sum_filter,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hh
  exact hh

theorem exact_I2 (C : X.Ledger) (hd : 0 < δ) (he : δ < 1/2) (hr : X.Reliable δ)
    (hf : Integrable (fun z => (C.queries x z i : ℝ)) X.μ) :
    let E := X.G x 0
    let q := X.μ.real E
    let alt := reports X (changeBit i x) (X.answer x 0)
    X.μ.real alt ≤ δ ∧ (∫ z in E, (1/7:ℝ)^C.queries x z i ∂X.μ) ≤ X.μ.real alt ∧
    q * Real.exp (-Real.log 7 * ((∫ z in E, (C.queries x z i : ℝ) ∂X.μ) / q)) ≤
      ∫ z in E, (1/7:ℝ)^C.queries x z i ∂X.μ := by
  refine ⟨wrong X hS x i hi hr,?_,(C.appendix_I2 hS hd he hr x hi hf).2⟩
  refine le_trans ?_ (same_submission X hS x i hi)
  apply integral_mono_ae (count_integrable (C.measurable_count x i))
    (count_integrable (X.measurable_calls x 0 i))
  filter_upwards [ae_restrict_of_ae (C.prefix_le x 0 le_rfl i)] with z hz
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.cast_le.mp hz)

end
end PaperMath.Observation.Experiment.OneBlock
