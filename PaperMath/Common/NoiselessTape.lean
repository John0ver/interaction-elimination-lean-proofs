module

public import PaperMath.Common.NoiselessQueryTree
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! Exact-coordinate verification with a private tape in an arbitrary probability
space. A tape selects a finite decision tree before the unknown input is read.
There is no bound on the tree depth over all tapes, and no finite or countable
assumption on the tape space. The lower bound retains any positive acceptance gap.
The extended-expectation form also covers infinite mean query counts. -/

@[expose] public section
namespace PaperMath
namespace NoiselessTape
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NoiselessVerification

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Measurability of the observable decisions, reads, and actual query counts.
The same tape-selected tree is evaluated at every possible input. -/
structure MeasurableStrategy (t : Ω → QueryTree ι) : Prop where
  accept : ∀ x, MeasurableSet {ω | (t ω).run x = true}
  read : ∀ x i, MeasurableSet {ω | i ∈ (t ω).reads x}
  calls : ∀ x, Measurable (fun ω => ((t ω).calls x : ℝ))

def acceptProbability (μ : Measure Ω) (t : Ω → QueryTree ι) (x : ι → ZMod 2) : ℝ :=
  ∫ ω, if (t ω).run x = true then (1 : ℝ) else 0 ∂μ

def queryProbability (μ : Measure Ω) (t : Ω → QueryTree ι)
    (z : ι → ZMod 2) (i : ι) : ℝ :=
  ∫ ω, if i ∈ (t ω).reads z then (1 : ℝ) else 0 ∂μ

def expectedCalls (μ : Measure Ω) (t : Ω → QueryTree ι) (z : ι → ZMod 2) : ℝ :=
  ∫ ω, ((t ω).calls z : ℝ) ∂μ

def extendedExpectedCalls (μ : Measure Ω) (t : Ω → QueryTree ι)
    (z : ι → ZMod 2) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((t ω).calls z : ℝ) ∂μ

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_event {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (fun ω => if ω ∈ s then (1 : ℝ) else 0) μ := by
  apply Integrable.of_bound (measurable_const.ite hs measurable_const).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun ω => by split_ifs <;> norm_num)

omit [Fintype ι] in
theorem integrable_accept {t : Ω → QueryTree ι} (ht : MeasurableStrategy t)
    (x : ι → ZMod 2) :
    Integrable (fun ω => if (t ω).run x = true then (1 : ℝ) else 0) μ :=
  (integrable_event (μ := μ) (ht.accept x)).congr (Filter.Eventually.of_forall fun ω => by
    by_cases h : (t ω).run x = true <;> simp [h])

omit [Fintype ι] in
theorem integrable_read {t : Ω → QueryTree ι} (ht : MeasurableStrategy t)
    (z : ι → ZMod 2) (i : ι) :
    Integrable (fun ω => if i ∈ (t ω).reads z then (1 : ℝ) else 0) μ :=
  (integrable_event (μ := μ) (ht.read z i)).congr (Filter.Eventually.of_forall fun ω => by
    by_cases h : i ∈ (t ω).reads z <;> simp [h])

/-- Integrating the actual pathwise witness gives the difference-set union bound. -/
theorem acceptance_gap_le_queryProbability {t : Ω → QueryTree ι}
    (ht : MeasurableStrategy t) (x z : ι → ZMod 2) :
    acceptProbability μ t z - acceptProbability μ t x ≤
      ∑ i ∈ differingCoordinates z x, queryProbability μ t z i := by
  have hi := integral_mono ((integrable_accept (μ := μ) ht z).sub (integrable_accept ht x))
    (integrable_finsetSum (differingCoordinates z x) (fun i _ => integrable_read ht z i))
    (fun ω => acceptance_gap_le_difference_reads (t ω) x z)
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (integrable_accept ht z) (integrable_accept ht x),
    integral_finsetSum _ (fun i _ => integrable_read ht z i)] at hi
  exact hi

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem queryProbability_nonneg (t : Ω → QueryTree ι) (z : ι → ZMod 2) (i : ι) :
    0 ≤ queryProbability μ t z i := by
  apply integral_nonneg
  intro ω
  change (0 : ℝ) ≤ if i ∈ (t ω).reads z then 1 else 0
  split_ifs <;> norm_num

/-- Actual query probabilities divided by the observed acceptance gap are a
fractional certificate; no certificate-cover condition is assumed. -/
theorem queryProbability_certificate {t : Ω → QueryTree ι}
    (ht : MeasurableStrategy t) (z : ι → ZMod 2) (D : Set (ι → ZMod 2))
    {h : ℝ} (hh : 0 < h)
    (hgap : ∀ x ∈ D, x ≠ z → h ≤ acceptProbability μ t z - acceptProbability μ t x) :
    IsCertificate z D (fun i => queryProbability μ t z i / h) := by
  refine ⟨fun i => div_nonneg (queryProbability_nonneg t z i) hh.le, ?_⟩
  intro x hx hne
  rw [← Finset.sum_div]
  exact (le_div_iff₀ hh).2 (by
    simpa only [one_mul] using
      (hgap x hx hne).trans (acceptance_gap_le_queryProbability ht x z))

private theorem sum_read_indicators_le_calls (t : QueryTree ι) (z : ι → ZMod 2) :
    (∑ i : ι, if i ∈ t.reads z then (1 : ℝ) else 0) ≤ (t.calls z : ℝ) := by
  have hc : (t.reads z).toFinset.card ≤ (t.reads z).length := List.toFinset_card_le _
  have heq : Finset.univ.filter (fun i => i ∈ t.reads z) = (t.reads z).toFinset := by
    ext i
    simp
  simp only [Finset.sum_boole, heq, QueryTree.calls]
  exact_mod_cast hc

/-- Distinct-coordinate query probabilities are bounded by the expected actual
list length, so repeated queries are charged as well. -/
theorem sum_queryProbability_le_expectedCalls {t : Ω → QueryTree ι}
    (ht : MeasurableStrategy t) (z : ι → ZMod 2)
    (hcalls : Integrable (fun ω => ((t ω).calls z : ℝ)) μ) :
    (∑ i, queryProbability μ t z i) ≤ expectedCalls μ t z := by
  have hi := integral_mono
    (integrable_finsetSum Finset.univ (fun i _ => integrable_read ht z i)) hcalls
    (fun ω => sum_read_indicators_le_calls (t ω) z)
  rw [integral_finsetSum _ (fun i _ => integrable_read ht z i)] at hi
  exact hi

/-- The arbitrary-positive-gap lower bound for any finite-mean measurable
private-tape strategy, with no restriction on the underlying probability space. -/
theorem gap_mul_tau_le_expectedCalls {t : Ω → QueryTree ι}
    (ht : MeasurableStrategy t) (z : ι → ZMod 2) (D : Set (ι → ZMod 2))
    {h : ℝ} (hh : 0 < h)
    (hgap : ∀ x ∈ D, x ≠ z → h ≤ acceptProbability μ t z - acceptProbability μ t x)
    (hcalls : Integrable (fun ω => ((t ω).calls z : ℝ)) μ) :
    h * tau z D ≤ expectedCalls μ t z := by
  have hcert := tau_le_certificate (queryProbability_certificate ht z D hh hgap)
  simp only [certificateMass, ← Finset.sum_div] at hcert
  have hmul := (le_div_iff₀ hh).1 hcert
  rw [mul_comm] at hmul
  exact hmul.trans (sum_queryProbability_le_expectedCalls ht z hcalls)

/-- The same lower bound in nonnegative extended expectation. This form makes
no finite-mean assumption; an infinite expected number of calls is covered. -/
theorem gap_mul_tau_le_extendedExpectedCalls {t : Ω → QueryTree ι}
    (ht : MeasurableStrategy t) (z : ι → ZMod 2) (D : Set (ι → ZMod 2))
    {h : ℝ} (hh : 0 < h)
    (hgap : ∀ x ∈ D, x ≠ z → h ≤ acceptProbability μ t z - acceptProbability μ t x) :
    ENNReal.ofReal (h * tau z D) ≤ extendedExpectedCalls μ t z := by
  have hn : 0 ≤ᵐ[μ] (fun ω => ((t ω).calls z : ℝ)) :=
    Filter.Eventually.of_forall (fun ω => Nat.cast_nonneg _)
  by_cases hc : Integrable (fun ω => ((t ω).calls z : ℝ)) μ
  · have he := ENNReal.ofReal_le_ofReal (gap_mul_tau_le_expectedCalls ht z D hh hgap hc)
    unfold expectedCalls at he
    rw [ofReal_integral_eq_lintegral_ofReal hc hn] at he
    exact he
  · have hinf : extendedExpectedCalls μ t z = ⊤ := by
      by_contra hf
      exact hc ((lintegral_ofReal_ne_top_iff_integrable
        (ht.calls z).aestronglyMeasurable hn).1 hf)
    rw [hinf]
    exact le_top

/-- Completeness and soundness separated by any positive gap give the lower
bound, without imposing numerical thresholds that the source leaves open. -/
theorem sound_verifier_lower {t : Ω → QueryTree ι}
    (ht : MeasurableStrategy t) (z : ι → ZMod 2) (D : Set (ι → ZMod 2))
    {c s : ℝ} (hcs : s < c) (hcomplete : c ≤ acceptProbability μ t z)
    (hsound : ∀ x ∈ D, x ≠ z → acceptProbability μ t x ≤ s) :
    ENNReal.ofReal ((c - s) * tau z D) ≤ extendedExpectedCalls μ t z := by
  apply gap_mul_tau_le_extendedExpectedCalls ht z D (sub_pos.2 hcs)
  intro x hx hne
  linarith [hsound x hx hne]

end
end NoiselessTape
end PaperMath
