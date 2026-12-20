module

public import PaperMath.Common.BridgeBeforeCount
public import PaperMath.Common.BridgeBeforeFailure
public import PaperMath.Common.BridgeBeforeLaw

/-! B.2 in the two original worlds, for any single changed coordinate of the first block. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Before

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

/-- The same bounded conditional weight is integrated on the two laws.
Its tilted integral is exactly the stopped count integral. -/
theorem appendix_B2 (C : X.Ledger) (i : ι) (hi : (X.stage i).val = 0)
    (hne : x i ≠ y i) (hs : ∀ k, k ≠ i → x k = y k) :
    ∃ f : StopRecord A E ι → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r, r ∉ supportSet X x y → f r = 0) ∧
      (∀ g : StopRecord A E ι → ℝ, (∫ r, f r * g r ∂stopLaw X x y x) =
        ∫ r, g r ∂projection X x y) ∧
      (∫ r, f r ∂stopLaw X x y y) ≤ X.μ.real (X.G y (m-1))ᶜ ∧
      (∫ z in E₀ X x, (1/7:ℝ) ^ Nτ X x y i z ∂X.μ) ≤ (∫ r, f r ∂stopLaw X x y y) ∧
      (∫ z in E₀ X x, (1/7:ℝ) ^ C.queries x z i ∂X.μ) ≤
        ∫ z in E₀ X x, (1/7:ℝ) ^ Nτ X x y i z ∂X.μ := by
  have hd : X.answer x 0 ≠ X.answer y 0 :=
    fun h => hne ((blockAnswer_eq_iff X.stage X.u x y 0).mp h i hi)
  obtain ⟨f,hf,hb,hz,he⟩ := Before.density X x y
  refine ⟨f,hf,hb,hz,he,failure X x y hd f hb hz,?_,attenuation X x y C i⟩
  let D := fun k : ι => decide (k = i)
  apply le_trans _ (likelihood (Q X x y) (first_measurable _ _ _ X.measurable)
    (X.privateA.prod X.privateE) X.nonnegative X.le_one (fun _ => none) 0 []
    (observedBits x) (observedBits y) D (affected X x y i hs) X.low X.high hf hb)
  have eq := he (discount D)
  rw [projection,integral_map (view_measurable X x y x).aemeasurable
    (discount_measurable D).aestronglyMeasurable] at eq
  apply le_of_eq
  apply eq.symm.trans
  exact integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)

end Before

end
end PaperMath.Bridge
