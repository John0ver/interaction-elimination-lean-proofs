module

public import PaperMath.Common.BridgeReportPattern
public import PaperMath.Common.BridgeReportMixture

/-! H.3–H.5. Identify the input and first-failure marginals on the common finite experiment. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {U : Type*} (S : Statistic A m U)

abbrev Atom := Tables X S × Word ι

def mix : Atom X S → ℝ := law (prob X S) prior

def message (y : Atom X S) := (y.1.val y.2).2

def event (y : Atom X S) := (y.1.val y.2).1

theorem mix_nn (y : Atom X S) : 0 ≤ mix X S y :=
  law_nn _ _ (prob_nn X S) (fun x => (prior_pos x).le) y

variable [Fintype U]

theorem mix_sum : ∑ y, mix X S y = 1 :=
  law_sum _ _ (prob_sum X S) prior_sum

theorem mix_prior : marginal (mix X S) Prod.snd = prior :=
  law_snd _ _ (prob_sum X S)

theorem mix_marginal {V : Type*} (g : Atom X S → V) (u : V)
    (hg : ∀ x, MeasurableSet {z | g (table X S z,x) = u}) :
    marginal (mix X S) g u =
      ∑ x : Word ι, prior x * X.μ.real {z | g (table X S z,x) = u} := by
  rw [marginal,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let F (t : Tables X S) : ℝ := if g (t,x) = u then 1 else 0
  have hi := (prob_integral X S F).2
  have he : (fun z => F (table X S z)) =
      {z | g (table X S z,x) = u}.indicator (fun _ => (1:ℝ)) := by
    funext z
    simp [Set.indicator,F]
  rw [he] at hi
  have ht : (∑ t, prob X S t * F t) = X.μ.real {z | g (table X S z,x) = u} :=
    hi.trans (integral_indicator_one (hg x))
  rw [← ht,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : g (t,x) = u <;> simp [F,h,mix,law,mul_comm]

theorem mix_event : marginal (mix X S) (event X S) = Acquisition.report (failureLaw X) := by
  have hs (j : Fin m) : marginal (mix X S) (event X S) (some j) = failureLaw X j := by
    rw [mix_marginal X S _ _ (fun x => flag_measurable X x (some j))]
    apply Finset.sum_congr rfl
    intro x _
    change prior x * X.μ.real {z | flag X x z = some j} = _
    simp only [flag_some,Set.ofPred_mem_eq]
  funext j
  cases j with
  | some i => exact hs i
  | none =>
    have ht := marginal_sum (mix X S) (event X S)
    rw [Fintype.sum_option,mix_sum] at ht
    simp only [hs] at ht
    exact eq_sub_of_add_eq ht

end Report

end
end PaperMath.Bridge
