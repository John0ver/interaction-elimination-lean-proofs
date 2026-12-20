module

public import PaperMath.Common.BridgeLabelLimit
public import PaperMath.Common.BridgeLabelLength

/-! E.2. Integrating against both private variables and taking the limit proves the stopped likelihood inequality. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

open scoped _root_.PaperMath.Bridge.Dual
open ViewTest.Opening.EndView
variable (j : Fin m) (D : ι → Bool)

omit [Fintype ι] [MeasurableSpace A] [MeasurableSpace E] in
theorem weighted_bounds (f : Space A E ι → ℝ) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    ∀ r, 0 ≤ weighted D f r ∧ weighted D f r ≤ 1 := by
  intro r
  unfold weighted Dual.attenuation
  exact ⟨mul_nonneg (by positivity) (hb _).1,
    (mul_le_of_le_one_left (hb _).1 (pow_le_one₀ (by norm_num) (by norm_num))).trans (hb _).2⟩

theorem prefix_integrable (q : ι → ZMod 2) (n : ℕ)
    (f : Space A E ι → ℝ) (hf : Measurable f) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    Integrable (fun z => f (prefixRecord X x y j q n z)) ((tapes X).prod X.noise) := by
  apply (integrable_const (1:ℝ)).mono'
    (hf.comp (prefix_measurable X x y j q n)).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hb _).1]
    exact (hb _).2

theorem average (t : A × E) (q : ι → ZMod 2) (n : ℕ) (f : Space A E ι → ℝ) :
    (∫ w, f (prefixRecord X x y j q n (t,w)) ∂X.noise) =
    (endings (joint X x y) t q j.val n [] []).mean X.p (observedBits q) (readTest f t) := by
  simpa only [realizeStream_eq_evaluate,endings_eq,mean,noise] using!
    realizeStream_integral X.nonnegative X.le_one (observedBits q)
      (endings (joint X x y) t q j.val n [] []) (readTest f t)

/-- Integrate the conditional finite-horizon comparison, then use the
pointwise stabilization of records under both probability measures. -/
theorem compare
    (hu : ∀ k, k < j.val → X.answer x k = X.answer y k)
    (hc : X.P.Covers j.val (observedBits x) (observedBits y) D)
    (f : Space A E ι → ℝ) (hf : Measurable f) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (h0 : ∀ a, f (a,none) = 0) :
    (∫ r, Dual.attenuation D r * f r ∂stoppedLaw X x y j x) ≤
      ∫ r, f r ∂stoppedLaw X x y j y := by
  have ht : Measurable (weighted D f) := (Dual.attenuation_measurable D).mul hf
  have hw := weighted_bounds D f hb
  apply le_of_tendsto_of_tendsto' (prefix_limit X x y j x _ ht hw)
    (prefix_limit X x y j y f hf hb)
  intro n
  have hi := prefix_integrable X x y j x n _ ht hw
  have hi' := prefix_integrable X x y j y n _ hf hb
  change (∫ z, weighted D f (prefixRecord X x y j x n z) ∂(tapes X).prod X.noise) ≤
    ∫ z, f (prefixRecord X x y j y n z) ∂(tapes X).prod X.noise
  rw [integral_prod _ hi,integral_prod _ hi']
  apply integral_mono hi.integral_prod_left hi'.integral_prod_left
  intro t
  dsimp only
  rw [average,average]
  simpa only [tally,List.countP_nil,pow_zero,one_mul] using!
    horizon (joint X x y) x y j.val D (fun _ _ => rfl) (fun _ _ => rfl)
      hu hc t f (fun _ => (hb _).1) h0 n [] [] (by simp [completed])

end EqualLabels

end
end PaperMath.Bridge
