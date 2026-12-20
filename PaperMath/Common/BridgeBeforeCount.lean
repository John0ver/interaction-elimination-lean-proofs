module

public import PaperMath.Common.BridgeBeforeEvent

/-! B.2. Discounting by the observed prefix count dominates discounting by all calls charged to that same coordinate. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Before

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

abbrev Nτ (i : ι) (z : Sample A E ι) := countAt i (view X x y x z).2.reads

theorem attenuation (C : X.Ledger) (i : ι) :
    (∫ z in E₀ X x, (1/7:ℝ) ^ C.queries x z i ∂X.μ) ≤
      ∫ z in E₀ X x, (1/7:ℝ) ^ Nτ X x y i z ∂X.μ := by
  let D := fun k : ι => decide (k = i)
  have h : Measurable (fun z => (1/7:ℝ) ^ Nτ X x y i z) :=
    (discount_measurable D).comp (view_measurable X x y x)
  have hi : Integrable (fun z => (1/7:ℝ) ^ Nτ X x y i z) X.μ := by
    apply (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  apply integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hi.integrableOn
  filter_upwards [ae_restrict_mem (X.measurable_signed x 0 [.completion]),
    ae_restrict_of_ae (C.prefix_le x 0 (Nat.zero_le _) i)] with z hz hc
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (((project_E₀ X x y z hz).2.2 i).trans (Nat.cast_le.mp hc))

theorem affected (i : ι) (hs : ∀ k, k ≠ i → x k = y k) :
    (Q X x y).Covers 0 (observedBits x) (observedBits y) (fun k => decide (k = i)) := by
  intro H k _ _ h
  by_cases hk : k = i
  · simp [hk]
  · exact (h (by simp [observedBits,hs k hk])).elim

end Before

end
end PaperMath.Bridge
