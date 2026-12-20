module

public import PaperMath.Common.ObservationJensen
public import PaperMath.Common.SameTape
public import PaperMath.Appendix.B1Geometry
public import PaperMath.Appendix.M1

/-! B.8 and E.2 on the actual binary matrix experiment. The prescribed labels
may be coarser than the expert record. Private abandonment may depend on
the whole record and does not have to be preserved by a label-fixing lift. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter
open Transcript.Protocol
open scoped Classical
variable {ι ρ κ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E]

/-- Data fixed before the world is drawn. The original tapes and an infinite
fresh-noise stream carry the common probability law. -/
structure Experiment (ι ρ A E : Type*) (m : ℕ) [Fintype ι] [MeasurableSpace A] [MeasurableSpace E] where
  M : Matrix ρ ι (ZMod 2)
  stage : ι → Fin m
  P : Rules ι (BlockAnswer ι) (ρ → ZMod 2) A E
  privateA : Measure A
  privateE : Measure E
  probA : IsProbabilityMeasure privateA
  probE : IsProbabilityMeasure privateE
  u : Bool
  p : ι → ℝ
  low : ∀ i, 1/8 ≤ p i
  high : ∀ i, p i ≤ 3/8
  measurable : P.MeasurablePolicy
  localQueries : P.LocalQueries (fun i => (stage i).val)

namespace Experiment
variable (X : Experiment ι ρ A E m)
instance probAgent : IsProbabilityMeasure X.privateA := X.probA
instance probExpert : IsProbabilityMeasure X.privateE := X.probE

theorem nonnegative (i : ι) : 0 ≤ X.p i := by linarith [X.low i]
theorem le_one (i : ι) : X.p i ≤ 1 := by linarith [X.high i]

abbrev μ : Measure (Sample A E ι) := law X.privateA X.privateE X.nonnegative X.le_one
abbrev answer (x : ι → ZMod 2) := blockAnswer X.stage X.u x
abbrev G (x : ι → ZMod 2) (stop : ℕ) : Set (Sample A E ι) :=
  X.P.eventualEvent (X.M.mulVec x) (X.answer x) stop (observedBits x)
    (some (.chosen (X.answer x stop)))
abbrev calls (x : ι → ZMod 2) (stop : ℕ) (z : Sample A E ι) (i : ι) : ℕ :=
  X.P.successCalls (X.M.mulVec x) (X.answer x) stop (observedBits x) z i

/-- Pointwise reliability of the entire chain. -/
def Reliable (δ : ℝ) : Prop := ∀ x, X.μ.real (X.G x (m-1))ᶜ ≤ δ

/-- Only prescribed expert bit values are constrained. Neither private
abandonment nor the chosen queries need be functions of the label. -/
def LabelBits (S : Matrix κ ι (ZMod 2)) : Prop :=
  ∀ x y, S.mulVec x = S.mulVec y → ∀ e H,
    X.P.expertBit (X.M.mulVec x) e H = X.P.expertBit (X.M.mulVec y) e H

theorem full_record_bits : X.LabelBits X.M := by
  intro x y h e H
  rw [h]

theorem measurable_G (x : ι → ZMod 2) (j : ℕ) : MeasurableSet (X.G x j) :=
  X.P.measurableSet_eventualEvent X.measurable _ _ _ _ _

theorem measurable_calls (x : ι → ZMod 2) (j : ℕ) (i : ι) :
    Measurable (fun z => X.calls x j z i) := by
  intro S _
  exact X.P.measurable_successTrace_test X.measurable (X.M.mulVec x) (X.answer x) j
    (observedBits x) (fun v => countAt i (successReads v) ∈ S)

theorem success_mass {δ : ℝ} (hrisk : X.Reliable δ) (x : ι → ZMod 2)
    (j : ℕ) (hj : j ≤ m-1) : 1 - δ ≤ X.μ.real (X.G x j) := by
  have hr := hrisk x
  rw [probReal_compl_eq_one_sub (X.measurable_G x (m-1))] at hr
  have h : X.G x (m-1) ⊆ X.G x j := X.P.success_subset_earlier _ _ _ _ hj _
  exact le_trans (by linarith) (measureReal_mono h)

/-- B.8 / E.2. The same statement holds on the successful prefix, or on
the smaller set of trajectories completing all remaining stages correctly. -/
theorem comparison (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    {δ : ℝ} (hrisk : X.Reliable δ) (x y : ι → ZMod 2) (j : Fin m)
    (stop : ℕ) (hstop : j.val ≤ stop) (he : S.mulVec x = S.mulVec y)
    (hprev : ∀ i, (X.stage i).val < j.val → x i = y i)
    (hdiff : ∃ i, (X.stage i).val = j.val ∧ x i ≠ y i) :
    (∫ z in X.G x stop,
      (1/7 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => (X.stage i).val = j.val ∧ x i ≠ y i),
        X.calls x stop z i) ∂X.μ) ≤ δ := by
  obtain ⟨i,hi,hne⟩ := hdiff
  have hanswer : X.answer x j.val ≠ X.answer y j.val :=
    fun h => hne ((blockAnswer_eq_iff X.stage X.u x y j.val).mp h i hi)
  obtain ⟨hc,hD⟩ := X.P.local_difference _ X.localQueries j.val (observedBits x) (observedBits y)
    (fun k hk => (observedBits_eq_iff x y k).mpr (hprev k hk))
  have h := X.P.same_tape_comparison X.privateA X.privateE X.nonnegative X.le_one
    X.measurable (X.M.mulVec x) (X.M.mulVec y) (X.answer x) (X.answer y) (m-1) stop j.val
    (by omega) hstop (observedBits x) (observedBits y) _
    (earlier_answers X.stage X.u x y j.val hprev) hanswer hc hD (hS x y he) X.low X.high
  simpa only [currentDifference,decide_eq_true_eq,ne_eq,observedBits_eq_iff] using h.trans (hrisk y)

end Experiment
end
end PaperMath.Observation
