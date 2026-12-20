module

public import PaperMath.Common.BridgeViewRestart
public import PaperMath.Common.BridgeViewDisintegration

/-! Measurable tests on correct submissions, with possible dependence on both tapes, and their limits. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
open scoped Topology
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

theorem countable_result : Countable (Result ι) := by
  have : Countable (PublicEvent (BlockAnswer ι)) := event_countable
  let code : PrefixTrace ι (BlockAnswer ι) → Option (BlockAnswer ι × State ι)
    | .chosen u K o => some (u,K,o)
    | .pending => none
  have h : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp [code]
  have : Countable (PrefixTrace ι (BlockAnswer ι)) := h.countable
  unfold Result; infer_instance

variable (x : Word ι) (j : ℕ) {M : ℝ} (D : A × E → Test (X.answer x j) M)
  (hd : ∀ r, Measurable fun t => (D t).reward r)

def outcome (n : ℕ) (z : Sample A E ι) := (D z.1).reward (X.tr n z x j)

def record (z : Sample A E ι) := X.P.successTrace (X.M.mulVec x)
  (X.answer x) j (observedBits x) z

def finalValue (z : Sample A E ι) := (D z.1).reward (record X x j z)

include hd in
theorem outcome_measurable (n : ℕ) : Measurable (outcome X x j D n) := by
  have : Countable (Result ι) := countable_result
  have h (r : Result ι) : MeasurableSet {z | X.tr n z x j = r} :=
    X.P.measurable_actualTrace_test (Ω := Sample A E ι) X.measurable
      (fun z => z.1.1) (fun z => z.1.2) (by fun_prop) (by fun_prop)
      (X.M.mulVec x) (X.answer x) j (observedBits x) (fun u => u = r) n [] [] Prod.snd measurable_snd
  apply choose_measurable h
  intro r
  refine ⟨_,(hd r).comp (measurable_fst (β := ℕ → ι → Bool)),?_⟩
  intro z hz
  simp only [outcome,hz,Function.comp_apply]

include hd in
theorem outcome_int (n : ℕ) : Integrable (outcome X x j D n) X.μ := by
  refine (integrable_const M).mono' (outcome_measurable X x j D hd n).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro z
  unfold outcome
  rw [Real.norm_of_nonneg ((D z.1).bounds _).1]
  exact ((D z.1).bounds _).2

include hd in
theorem final_int : Integrable (finalValue X x j D) X.μ := by
  have : Countable (Result ι) := countable_result
  have h (r : Result ι) : MeasurableSet {z | record X x j z = r} :=
    X.P.measurable_successTrace_test X.measurable (X.M.mulVec x) (X.answer x) j (observedBits x)
      (fun u => u = r)
  apply (integrable_const M).mono'
  · apply Measurable.aestronglyMeasurable
    apply choose_measurable h
    intro r
    refine ⟨_,(hd r).comp (measurable_fst (β := ℕ → ι → Bool)),?_⟩
    intro z hz
    simp only [finalValue,hz,Function.comp_apply]
  apply Eventually.of_forall
  intro z
  unfold finalValue
  rw [Real.norm_of_nonneg ((D z.1).bounds _).1]
  exact ((D z.1).bounds _).2

include hd in
theorem outcome_limit :
    Tendsto (fun n => ∫ z, outcome X x j D n z ∂X.μ) atTop
      (𝓝 (∫ z, finalValue X x j D z ∂X.μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (outcome_int X x j D hd n).aestronglyMeasurable) (integrable_const _)
  · intro n
    apply Eventually.of_forall
    intro z
    unfold outcome
    rw [Real.norm_of_nonneg ((D z.1).bounds _).1]
    exact ((D z.1).bounds _).2
  apply Eventually.of_forall
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [X.P.successful_statistic_stable (X.M.mulVec x)
    (X.answer x) j (observedBits x) (D z.1).reward (D z.1).support z] with n hn
  exact hn.symm

def fixed (n : ℕ) (t : A × E) := fresh X t x j n [] [] (D t).reward

theorem fixed_eq (n : ℕ) : fixed X x j D n =
    fun t => ∫ w, outcome X x j D n (t,w) ∂X.noise := by
  funext t
  exact fresh_eq X _ _ _ _ _ _ _

include hd in
theorem fixed_int (n : ℕ) :
    Integrable (fixed X x j D n) (X.privateA.prod X.privateE) := by
  rw [fixed_eq]
  exact (show Integrable (outcome X x j D n) ((X.privateA.prod X.privateE).prod X.noise)
    from outcome_int X x j D hd n).integral_prod_left

include hd in
theorem fixed_integral (n : ℕ) :
    (∫ z, outcome X x j D n z ∂X.μ) =
      ∫ t, fixed X x j D n t ∂(X.privateA.prod X.privateE) := by
  rw [fixed_eq]
  exact integral_prod _ (outcome_int X x j D hd n)

end Opening
end ViewTest

end
end PaperMath.Bridge
