module

public import PaperMath.Common.FiniteProductMeasure
public import PaperMath.Common.BSCTail

/-! The actual BSC finite-product instantiation of (C.5). -/
@[expose] public section
namespace PaperMath
namespace BSC
noncomputable section
open MeasureTheory ProbabilityTheory FiniteProductLaw
open scoped Classical

/-- Under the opposite true bit, the actual finite BSC tape has cap-without-
crossing probability at most 1/16, before imposing any earlier stopping. -/
theorem finite_opposite_tail (p : ℝ) (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (T : ℕ) (hT : 1 ≤ T) :
    expect (oppositeWeight p) (fun w : Fin (bitTestCap T) → Bool =>
      if (∑ i, step p (w i)) < Real.log (10 * (T : ℝ)) then 1 else 0) ≤ (1 : ℝ) / 16 := by
  have hw := response_weights (p := p) (by linarith) (by linarith)
  let μ := pathMeasure (oppositeWeight p) hw.2.2.1 hw.2.2.2 (bitTestCap T)
  let X : Fin (bitTestCap T) → (Fin (bitTestCap T) → Bool) → ℝ := fun i w => step p (w i)
  have hi : iIndepFun X μ := path_independent _ _ _ _ (fun _ => step p)
  have hm : ∀ i, AEMeasurable (X i) μ := fun i => (measurable_of_finite (X i)).aemeasurable
  have hb : ∀ i, ∀ᵐ w ∂μ, X i w ∈ Set.Icc (-Real.log 7) (Real.log 7) := by
    intro i
    exact Filter.Eventually.of_forall (fun w => step_bounds hp hp' (w i))
  have hmean : ∀ i, (1 : ℝ) / 8 ≤ ∫ w, X i w ∂μ := by
    intro i
    have he : (∫ w, X i w ∂μ) = oppositeMean p := by
      change (∫ w, step p (w i) ∂pathMeasure (oppositeWeight p) hw.2.2.1 hw.2.2.2 _) = _
      rw [integral_coordinate]
      simp only [Fintype.sum_bool, oppositeWeight, oppositeMean, Bool.false_eq_true, ite_false, ite_true]
      ring
    rw [he]
    have hd := drift_bounds hp hp'
    linarith [hd.2.2.1, hd.2.2.2]
  have h := (lower_tail_at_bitTestCap μ T hT X hi hm hb hmean).1.trans
    (bitTestCap_exponential_bound T hT)
  change (pathMeasure (oppositeWeight p) hw.2.2.1 hw.2.2.2 (bitTestCap T)).real
    {w | (∑ i, step p (w i)) < Real.log (10 * (T : ℝ))} ≤ _ at h
  rw [pathMeasure_event] at h
  exact h

end
end BSC
end PaperMath
