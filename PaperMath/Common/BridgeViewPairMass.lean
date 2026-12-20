module

public import PaperMath.Common.BridgeViewPairChain
public import PaperMath.Common.BridgeViewPairActual
public import PaperMath.Common.BridgeViewPairExact
public import PaperMath.Common.BridgeViewFresh
public import PaperMath.Common.BridgeViewFinite
public import PaperMath.Common.BridgeViewValues

/-! B.48–B.51. Select representatives in the actual posterior and compare their mass-weighted conditional means. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

open Observation Observation.Experiment ViewTest.Opening

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (z : Sample A E ι) (j : Fin m)

open FiniteConditioning
variable (x y : Word ι)

def mass : ℝ :=
  dist (ViewTest.Opening.law (key X z j) x) (restrictRoot X.stage j) (restrictRoot X.stage j y)

theorem mass_ratio (hk : key X z j x = key X z j y) :
    mass X z j x y =
      marginal prior (tag X z j) (tag X z j y) / marginal prior (key X z j) (key X z j x) := by
  rw [mass,law_dist,conditional,hk]
  rfl

/-- Decompose the expectation at the observed past and keep just one root.
All hidden continuations within that root retain their conditional weights. -/
theorem mass_mul (hk : key X z j x = key X z j y)
    (F : Word ι → ℝ) (hf : ∀ w, 0 ≤ F w) :
    mass X z j x y * (∫ w, F w ∂posterior X z j y) ≤
      ∫ w, F w ∂ViewTest.Opening.law (key X z j) x := by
  rw [mass_ratio X z j x y hk,integrate_law,integrate_law,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [ViewTest.Opening.atom,ViewTest.Opening.atom]
  have ht := fiber_mass (tag X z j) y
  have hv := fiber_mass (key X z j) x
  by_cases h : tag X z j w = tag X z j y
  · have hw : key X z j w = key X z j x := (congrArg Prod.fst h).trans hk.symm
    rw [ite_eq_left h,ite_eq_left hw]
    apply le_of_eq
    field_simp
  · rw [ite_eq_right h,zero_div,zero_mul,mul_zero]
    exact mul_nonneg (div_nonneg (by split_ifs; exact (prior_pos w).le; exact le_rfl) hv.le) (hf w)

theorem representative (u : Root X.stage j)
    (hp : 0 < dist (ViewTest.Opening.law (key X z j) x) (restrictRoot X.stage j) u) :
    ∃ w, key X z j x = key X z j w ∧ restrictRoot X.stage j w = u := by
  by_contra! h
  have h0 : ∀ᵐ w ∂ViewTest.Opening.law (key X z j) x, restrictRoot X.stage j w ≠ u :=
    (supported (key X z j) x).mono fun w he => h w he.symm
  have h1 : (ViewTest.Opening.law (key X z j) x) {w | restrictRoot X.stage j w = u} = 0 := by
    rw [ae_iff] at h0
    simpa only [not_not] using h0
  simp [dist,Measure.real,h1] at hp

/-- Choose both roots as actual hidden words in the same observed fiber. -/
theorem heavy (hb : stageWidth X.stage j ≤ 4)
    (hh : 1/2 ≤ (slice X z j x hb).entropy) :
    ∃ a b, key X z j x = key X z j a ∧ key X z j x = key X z j b ∧
      restrictRoot X.stage j a ≠ restrictRoot X.stage j b ∧
      1/16 ≤ mass X z j x a ∧ 1/1024 ≤ mass X z j x b := by
  let s := slice X z j x hb
  have hr : Real.log 2 / 2 ≤ finiteEntropy (dist s.μ s.label) := by
    have h := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hh
    exact le_trans (by rw [one_div,inv_mul_eq_div]) h
  obtain ⟨u,v,huv,hu,hv⟩ := roots X.stage j s.label s.fibers hb hr
  obtain ⟨a,hka,ha⟩ := representative X z j x u (lt_of_lt_of_le (by norm_num) hu)
  obtain ⟨b,hkb,hb'⟩ := representative X z j x v (lt_of_lt_of_le (by norm_num) hv)
  refine ⟨a,b,hka,hkb,?_,?_,?_⟩
  · rwa [ha,hb']
  · rw [mass,ha]; exact hu
  · rw [mass,hb']; exact hv

end PairLaw
end ViewTest

end
end PaperMath.Bridge
