module

public import PaperMath.Common.AdviceCover

/-! Integrate the finite-prefix cover before taking the limit.
The bound is valid even when a fixed script has nonterminating paths. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open Transcript Transcript.Protocol Advice MeasureTheory Filter
open scoped Classical Topology
variable {ι ρ A E κ : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E 1)
  [Fintype κ] {keep : Public ι → Prop} {g : E → κ → Public ι → Bool}

abbrev tested (keep : Public ι → Prop) (t n : ℕ) (x : ι → ZMod 2) (z : Sample A E ι) :=
  accept keep t (X.answer x 0)
    (X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) 0 n z.2 (observedBits x))

abbrev retainedTest (keep : Public ι → Prop) (t : ℕ) (x : ι → ZMod 2) (z : Sample A E ι) :=
  accept keep t (X.answer x 0) (X.P.successTrace (X.M.mulVec x) (X.answer x) 0 (observedBits x) z)

theorem cover_finite (hr : 0 < (Fintype.card ι:ℝ)) (hc : X.Cover keep g) (t n : ℕ) :
    (∑ x, ∫ z, X.tested keep t n x z ∂X.μ) ≤
      Fintype.card κ * (envelope (Fintype.card ι) t * Fintype.card (ι → ZMod 2)) := by
  let ν := X.privateA.prod X.privateE
  have hf (x) := X.P.trace_expectation X.privateA X.privateE X.nonnegative X.le_one
    X.measurable (X.M.mulVec x) (X.answer x) 0 n (observedBits x)
    (accept keep t (X.answer x 0)) (fun v => (accept_bounds _ _ _ v).2)
  have hh (x) : (∫ z, X.tested keep t n x z ∂X.μ) =
      ∫ ae, X.adviceMean keep t n x ae ∂ν := (hf x).2.symm
  simp_rw [hh]
  rw [← integral_finsetSum _ fun x _ => (hf x).1]
  have h := integral_mono (integrable_finsetSum _ fun x _ => (hf x).1)
    (integrable_const _) (X.cover_tapes hr hc t n)
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

theorem test_integrable (keep : Public ι → Prop) (t : ℕ) (x : ι → ZMod 2) :
    Integrable (X.retainedTest keep t x) X.μ := by
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    intro S _
    exact X.P.measurable_successTrace_test X.measurable (X.M.mulVec x) (X.answer x)
      0 (observedBits x) (fun v => accept keep t (X.answer x 0) v ∈ S)
  · exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact (accept_bounds _ _ _ _).2

theorem cover_limit (hr : 0 < (Fintype.card ι:ℝ)) (hc : X.Cover keep g) (t : ℕ) :
    (∑ x, ∫ z, X.retainedTest keep t x z ∂X.μ) ≤
      Fintype.card κ * (envelope (Fintype.card ι) t * Fintype.card (ι → ZMod 2)) := by
  have ht (x) : Tendsto (fun n => ∫ z, X.tested keep t n x z ∂X.μ)
      atTop (𝓝 (∫ z, X.retainedTest keep t x z ∂X.μ)) := by
    refine X.P.success_integral_limit X.measurable X.μ (X.M.mulVec x) (X.answer x)
      0 (observedBits x) (accept keep t (X.answer x 0)) ?_ (fun v => (accept_bounds _ _ _ v).2)
    intro v h
    by_contra hx
    obtain ⟨L,o,he,_⟩ := accept_spec hx
    exact h L o he
  exact le_of_tendsto (tendsto_finsetSum Finset.univ fun x _ => ht x)
    (Eventually.of_forall (X.cover_finite hr hc t))

end
end PaperMath.Observation.Experiment
