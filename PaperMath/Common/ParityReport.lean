module

public import PaperMath.Appendix.I1
public import PaperMath.Common.CompleteKernel

/-! I.3. The stopped event asks for a single parity value. All other
input coordinates may be present. The argument needs equality of the
record only under the relevant single-coordinate changes. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter Transcript.Protocol
open scoped Classical ENNReal
variable {ι T A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]

def parityValue (S : Finset ι) (x : ι → ZMod 2) := ∑ i ∈ S, x i

omit [Fintype ι] in
theorem parity_change (S : Finset ι) (x : ι → ZMod 2) (i : ι) (hi : i ∈ S) :
    parityValue S x ≠ parityValue S (x + Pi.single i 1) := by
  simp [parityValue,Finset.sum_add_distrib,Pi.single_apply,hi]

structure ParityTask (ι T A E : Type*) [MeasurableSpace A] [MeasurableSpace E] where
  S : Finset ι
  record : (ι → ZMod 2) → T
  blind : ∀ x i, i ∈ S → record x = record (x + Pi.single i 1)
  P : Rules ι (ZMod 2) T A E
  privateA : Measure A
  privateE : Measure E
  probA : IsProbabilityMeasure privateA
  probE : IsProbabilityMeasure privateE
  p : ι → ℝ
  low : ∀ i, 1/8 ≤ p i
  high : ∀ i, p i ≤ 3/8
  measurable : P.MeasurablePolicy
  localQueries : P.LocalQueries (fun _ => 0)

namespace ParityTask
variable (X : ParityTask ι T A E) {δ : ℝ}
instance probAgent : IsProbabilityMeasure X.privateA := X.probA
instance probExpert : IsProbabilityMeasure X.privateE := X.probE

omit [Fintype ι] in
theorem nonnegative (i : ι) : 0 ≤ X.p i := by linarith [X.low i]
omit [Fintype ι] in
theorem le_one (i : ι) : X.p i ≤ 1 := by linarith [X.high i]

abbrev μ := law X.privateA X.privateE X.nonnegative X.le_one
def target (x : ι → ZMod 2) : ℕ → ZMod 2 := fun _ => parityValue X.S x
def correct (x : ι → ZMod 2) :=
  X.P.eventualEvent (X.record x) (X.target x) 0 (observedBits x)
    (some (.chosen (X.target x 0)))
def reliable (δ : ℝ) := ∀ x, X.μ.real (X.correct x)ᶜ ≤ δ
def paidReads (x : ι → ZMod 2) (z : Sample A E ι) (i : ι) :=
  X.P.successCalls (X.record x) (X.target x) 0 (observedBits x) z i

theorem correct_mass (hr : X.reliable δ) (x : ι → ZMod 2) :
    1-δ ≤ X.μ.real (X.correct x) := by
  have hm : MeasurableSet (X.correct x) := X.P.measurableSet_eventualEvent X.measurable _ _ _ _ _
  have h := hr x
  rw [probReal_compl_eq_one_sub hm] at h
  linarith

theorem measurable_reads (x : ι → ZMod 2) (i : ι) :
    Measurable (fun z => X.paidReads x z i) := by
  intro U _
  exact X.P.measurable_successTrace_test X.measurable (X.record x) (X.target x) 0
    (observedBits x) (fun v => countAt i (successReads v) ∈ U)

theorem flip (hr : X.reliable δ) (x : ι → ZMod 2) (i : ι) (hi : i ∈ X.S) :
    (∫ z in X.correct x, (1/7:ℝ)^X.paidReads x z i ∂X.μ) ≤ δ := by
  let y := x + Pi.single i (1 : ZMod 2)
  have hs (k : ι) (hk : k ≠ i) : x k = y k := by simp [y,Pi.single_eq_of_ne hk]
  have hdiff : X.target x 0 ≠ X.target y 0 := parity_change X.S x i hi
  have he : X.record x = X.record y := X.blind x i hi
  let d := fun k => decide (k = i)
  have hc : X.P.Covers 0 (observedBits x) (observedBits y) d := by
    intro H k _ _ h
    apply decide_eq_true
    by_contra hk
    exact h ((observedBits_eq_iff x y k).mpr (hs k hk))
  have hD : X.P.EndsAt 0 d := by
    intro H k hh hk
    exact (ne_of_lt hh (X.localQueries H k hk)).elim
  have h := X.P.same_tape_comparison X.privateA X.privateE X.nonnegative X.le_one
    X.measurable (X.record x) (X.record y) (X.target x) (X.target y) 0 0 0
    le_rfl le_rfl (observedBits x) (observedBits y) d (by simp) hdiff hc hD
    (by rw [he]; simp) X.low X.high
  have hu : Finset.univ.filter (fun k => d k = true) = {i} := by ext; simp [d]
  simp only [hu,Finset.sum_singleton] at h
  exact h.trans (hr y)

end ParityTask
end
end PaperMath.Observation
