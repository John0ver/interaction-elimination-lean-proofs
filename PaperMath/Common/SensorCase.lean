module

public import PaperMath.Common.SensorCounts

/-! A finite menu of local binary tests on the same workflow. Extend the change of measure in B.8 using the coordinates on which each test depends. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open MeasureTheory Filter Transcript.Protocol Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E]

/-- Data fixed before the world is drawn. The original tapes and an infinite
fresh-noise stream carry the common probability law. -/
structure Experiment (ι ρ I A E : Type*) (m : ℕ) [Fintype ι] [Fintype I] [MeasurableSpace A] [MeasurableSpace E] where
  M : Matrix ρ ι (ZMod 2)
  stage : ι → Fin m
  slot : I → Fin m
  cover : I → Finset ι
  marked : ∀ k, (cover k).Nonempty
  local_cover : ∀ k i, i ∈ cover k → stage i = slot k
  data : (ι → ZMod 2) → I → Bool
  reads_only : ∀ x y k, (∀ i ∈ cover k, x i = y i) → data x k = data y k
  P : Rules I (BlockAnswer ι) (ρ → ZMod 2) A E
  privateA : Measure A
  privateE : Measure E
  probA : IsProbabilityMeasure privateA
  probE : IsProbabilityMeasure privateE
  u : Bool
  p : I → ℝ
  low : ∀ i, 1/8 ≤ p i
  high : ∀ i, p i ≤ 3/8
  measurable : P.MeasurablePolicy
  localQueries : P.LocalQueries (fun i => (slot i).val)

namespace Experiment
variable (X : Experiment ι ρ I A E m)
instance probAgent : IsProbabilityMeasure X.privateA := X.probA
instance probExpert : IsProbabilityMeasure X.privateE := X.probE

theorem nonnegative (i : I) : 0 ≤ X.p i := by linarith [X.low i]
theorem le_one (i : I) : X.p i ≤ 1 := by linarith [X.high i]

abbrev μ : Measure (Sample A E I) := law X.privateA X.privateE X.nonnegative X.le_one
abbrev answer (x : ι → ZMod 2) := blockAnswer X.stage X.u x
abbrev G (x : ι → ZMod 2) (stop : ℕ) : Set (Sample A E I) :=
  X.P.eventualEvent (X.M.mulVec x) (X.answer x) stop (X.data x)
    (some (.chosen (X.answer x stop)))
abbrev calls (x : ι → ZMod 2) (stop : ℕ) (z : Sample A E I) (i : ι) : ℕ :=
  spread X.cover (X.P.successCalls (X.M.mulVec x) (X.answer x) stop (X.data x) z) i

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
    (X.data x) (fun v => spread X.cover (fun k => countAt k (successReads v)) i ∈ S)

theorem success_mass {δ : ℝ} (hrisk : X.Reliable δ) (x : ι → ZMod 2)
    (j : ℕ) (hj : j ≤ m-1) : 1 - δ ≤ X.μ.real (X.G x j) := by
  have hr := hrisk x
  rw [probReal_compl_eq_one_sub (X.measurable_G x (m-1))] at hr
  have h : X.G x (m-1) ⊆ X.G x j := X.P.success_subset_earlier _ _ _ _ hj _
  exact le_trans (by linarith) (measureReal_mono h)


theorem key_prev {j : ℕ} {x y : ι → ZMod 2}
    (h : ∀ i, (X.stage i).val < j → x i = y i) :
    ∀ k, (X.slot k).val < j → X.data x k = X.data y k := by
  intro k hk
  exact X.reads_only x y k fun i hi => h i (by rwa [X.local_cover k i hi])

theorem witness {x y : ι → ZMod 2} {j : ℕ} {k : I}
    (hk : currentDifference (fun a => (X.slot a).val) j (X.data x) (X.data y) k = true) :
    ∃ i, (X.stage i).val = j ∧ x i ≠ y i ∧ i ∈ X.cover k := by
  simp only [currentDifference, decide_eq_true_eq] at hk
  by_contra! hn
  exact hk.2 (X.reads_only x y k fun i hi => by
    by_contra hne
    exact hn i (by rw [X.local_cover k i hi]; exact hk.1) hne hi)

abbrev raw (x : ι → ZMod 2) (stop : ℕ) (z : Sample A E I) :=
  X.P.successCalls (X.M.mulVec x) (X.answer x) stop (X.data x) z

theorem discount (x y : ι → ZMod 2) (stop j : ℕ) (B : Set (Sample A E I)) :
    (∫ z in B, (1/7 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i =>
      (X.stage i).val = j ∧ x i ≠ y i), X.calls x stop z i) ∂X.μ) ≤
    ∫ z in B, (1/7 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k =>
      currentDifference (fun a => (X.slot a).val) j (X.data x) (X.data y) k = true),
        X.raw x stop z k) ∂X.μ := by
  have hm : ∀ k, Measurable (fun z => X.raw x stop z k) := by
    intro k S _
    exact X.P.measurable_successTrace_test X.measurable (X.M.mulVec x) (X.answer x) stop
      (X.data x) (fun v => countAt k (successReads v) ∈ S)
  apply integral_mono
    (count_integrable (Finset.measurable_sum _ (fun i _ => X.measurable_calls x stop i)))
    (count_integrable (Finset.measurable_sum _ (fun k _ => hm k)))
  intro z
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  apply charge X.cover (X.raw x stop z)
  intro k hk
  obtain ⟨i,hi,hne,hc⟩ := X.witness (Finset.mem_filter.mp hk).2
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hne⟩,hc⟩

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
  obtain ⟨hc,hD⟩ := X.P.local_difference _ X.localQueries j.val (X.data x) (X.data y)
    (X.key_prev hprev)
  have h := X.P.same_tape_comparison X.privateA X.privateE X.nonnegative X.le_one
    X.measurable (X.M.mulVec x) (X.M.mulVec y) (X.answer x) (X.answer y) (m-1) stop j.val
    (by omega) hstop (X.data x) (X.data y) _
    (earlier_answers X.stage X.u x y j.val hprev) hanswer hc hD (hS x y he) X.low X.high
  exact (X.discount x y stop j.val (X.G x stop)).trans (h.trans (hrisk y))

end Experiment

end
end PaperMath.Sensors
