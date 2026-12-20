module

public import PaperMath.Common.FiniteProductLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Equality between actual finite product weights and their probability measure.
This connects finite-path stopping proofs to library concentration inequalities. -/
@[expose] public section
namespace PaperMath
namespace FiniteProductLaw
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

def atomPMF (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hs]
    simp)

def atomMeasure (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) : Measure α :=
  (atomPMF p hp hs).toMeasure

instance atomMeasure_probability (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    IsProbabilityMeasure (atomMeasure p hp hs) := by
  unfold atomMeasure
  infer_instance

def pathMeasure (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (T : ℕ) :
    Measure (Fin T → α) := Measure.pi (fun _ => atomMeasure p hp hs)

instance pathMeasure_probability (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (T : ℕ) : IsProbabilityMeasure (pathMeasure p hp hs T) := by
  unfold pathMeasure
  infer_instance

theorem atomMeasure_singleton (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (x : α) : atomMeasure p hp hs {x} = ENNReal.ofReal (p x) := by
  rw [atomMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  rfl

theorem atomMeasure_singleton_real (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (x : α) : (atomMeasure p hp hs).real {x} = p x := by
  rw [measureReal_def, atomMeasure_singleton, ENNReal.toReal_ofReal (hp x)]

theorem pathMeasure_singleton_real (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) {T : ℕ} (w : Fin T → α) :
    (pathMeasure p hp hs T).real {w} = weight p w := by
  simp only [measureReal_def, pathMeasure, Measure.pi_singleton, atomMeasure_singleton,
    ENNReal.toReal_prod, ENNReal.toReal_ofReal (hp _), weight]

theorem integral_atomMeasure (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (f : α → ℝ) :
    (∫ x, f x ∂atomMeasure p hp hs) = ∑ x, p x * f x := by
  rw [integral_fintype Integrable.of_finite]
  simp only [atomMeasure_singleton_real, smul_eq_mul]

theorem integral_pathMeasure (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) {T : ℕ} (f : (Fin T → α) → ℝ) :
    (∫ w, f w ∂pathMeasure p hp hs T) = expect p f := by
  rw [integral_fintype Integrable.of_finite]
  simp only [pathMeasure_singleton_real, smul_eq_mul, expect]

theorem pathMeasure_event (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) {T : ℕ} (s : Set (Fin T → α)) :
    (pathMeasure p hp hs T).real s = expect p (fun w => if w ∈ s then 1 else 0) := by
  have h := sum_measureReal_singleton (μ := pathMeasure p hp hs T) s.toFinset
  rw [Set.coe_toFinset] at h
  rw [← h]
  simp only [pathMeasure_singleton_real, expect, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter]
  congr 1
  ext w
  simp

theorem path_independent (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (T : ℕ) (f : Fin T → α → ℝ) :
    iIndepFun (fun i w => f i (w i)) (pathMeasure p hp hs T) := by
  apply iIndepFun_pi
  intro i
  exact (measurable_of_finite (f i)).aemeasurable

theorem integral_coordinate (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) {T : ℕ} (i : Fin T) (f : α → ℝ) :
    (∫ w, f (w i) ∂pathMeasure p hp hs T) = ∑ x, p x * f x := by
  rw [pathMeasure, integral_comp_eval (Integrable.of_finite.aestronglyMeasurable)]
  exact integral_atomMeasure p hp hs f

end
end FiniteProductLaw
end PaperMath
