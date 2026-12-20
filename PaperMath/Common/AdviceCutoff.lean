module

public import PaperMath.Common.AdviceLimit
public import PaperMath.Common.AcquisitionAverage

/-! The two Markov penalties are charged on every sample, including
failure. A zero coefficient on paid messages does not require a finite
communication expectation. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open Transcript Transcript.Protocol Advice MeasureTheory Filter
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E 1} (C : X.Ledger)
  {keep : Public ι → Prop} {d δ : ℝ}

def FiniteReads : Prop := ∀ x i, Integrable (fun z => (C.queries x z i:ℝ)) X.μ
def FinitePaid : Prop := ∀ x, Integrable (fun z => (C.paid x z:ℝ)) X.μ

def uniformPaid := (∑ x, C.meanPaid x) / Fintype.card (ι → ZMod 2)
def uniformReads := (∑ x, ∑ i, C.meanQueries x i) / Fintype.card (ι → ZMod 2)

theorem uniformPaid_nonneg : 0 ≤ C.uniformPaid :=
  div_nonneg (Finset.sum_nonneg fun _ _ => C.meanPaid_nonneg _) (Nat.cast_nonneg _)
theorem uniformReads_nonneg : 0 ≤ C.uniformReads :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => C.meanQueries_nonneg _ _) (Nat.cast_nonneg _)

theorem paid_scaled (h : d = 0 ∨ C.FinitePaid) (x : ι → ZMod 2) :
    Integrable (fun z => d * (C.paid x z:ℝ)) X.μ := by
  rcases h with rfl|h
  · simp
  · exact (h x).const_mul _

theorem markov_path (hd : 0 ≤ d)
    (hkeep : ∀ H, keep H ∨ 1 ≤ d * paidLength H)
    (t : ℕ) (x : ι → ZMod 2) :
    ∀ᵐ z ∂X.μ, (X.G x 0).indicator (fun _ => (1:ℝ)) z ≤
      X.retainedTest keep t x z + d * C.paid x z +
        (∑ i, (C.queries x z i:ℝ)) / ((t:ℝ)+1) := by
  filter_upwards [C.records x] with z hz
  have hp : 0 ≤ X.retainedTest keep t x z := (accept_bounds _ _ _ _).1
  have hc : 0 ≤ d * C.paid x z := by positivity
  have hq : 0 ≤ (∑ i, (C.queries x z i:ℝ)) / ((t:ℝ)+1) := by positivity
  by_cases h : z ∈ X.G x 0
  · obtain ⟨n,H,o,he,ht⟩ := X.P.successTrace_witness _ _ _ _ z h
    obtain ⟨ho,hb⟩ := (hz 0 le_rfl n H o he).2 rfl
    rw [Set.indicator_of_mem h]
    rcases hkeep H with hk|hk
    · by_cases hl : o.length ≤ t
      · have e : X.retainedTest keep t x z = 1 := by
          rw [retainedTest,ht,accept,ite_eq_left ⟨rfl,hk,hl⟩]
        linarith only [e,hc,hq]
      · have h1 : 1 ≤ (∑ i, (C.queries x z i:ℝ)) / ((t:ℝ)+1) := by
          rw [le_div_iff₀ (by positivity),one_mul]
          unfold queries
          rw [sum_queries,← ho]
          exact_mod_cast (show t+1 ≤ o.length by omega)
        linarith only [h1,hc,hp]
    · rw [hb] at hk
      linarith only [hk,hp,hq]
  · rw [Set.indicator_of_notMem h]
    exact add_nonneg (add_nonneg hp hc) hq

theorem markov_world (hrisk : X.Reliable δ)
    (hd : 0 ≤ d) (hkeep : ∀ H, keep H ∨ 1 ≤ d * paidLength H)
    (hp : d = 0 ∨ C.FinitePaid) (hq : C.FiniteReads)
    (t : ℕ) (x : ι → ZMod 2) :
    1-δ ≤ (∫ z, X.retainedTest keep t x z ∂X.μ) + d * C.meanPaid x +
      (∑ i, C.meanQueries x i) / ((t:ℝ)+1) := by
  have hu := (integrable_const (μ := X.μ) (1:ℝ)).indicator (X.measurable_G x 0)
  have hv := X.test_integrable keep t x
  have hpa := C.paid_scaled hp x
  have hqa := integrable_finsetSum Finset.univ fun i _ => hq x i
  have hvp : Integrable (fun z => X.retainedTest keep t x z + d * C.paid x z) X.μ := hv.add hpa
  have hi := integral_mono_ae hu (hvp.add (hqa.div_const ((t:ℝ)+1)))
    (C.markov_path hd hkeep t x)
  simp only [Pi.add_apply] at hi
  have hm : (∫ z, (X.G x 0).indicator (fun _ => (1:ℝ)) z ∂X.μ) = X.μ.real (X.G x 0) :=
    integral_indicator_one (X.measurable_G x 0)
  rw [hm,
    integral_add hvp (hqa.div_const _),integral_add hv hpa,
    integral_const_mul,integral_div,integral_finsetSum _ (fun i _ => hq x i)] at hi
  exact (X.success_mass hrisk x 0 le_rfl).trans hi

end
end PaperMath.Observation.Experiment.Ledger
