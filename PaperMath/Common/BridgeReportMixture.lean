module

public import PaperMath.Common.BridgeViewAllLower
public import PaperMath.Appendix.H1

/-! H.5–H.7. Exact marginal and conditional laws of an independent input and a finite tape partition. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report


variable {τ α U : Type*} [Fintype τ] [Fintype α] [Fintype U]
  (q : τ → ℝ) (p : α → ℝ)

def law (y : τ × α) := q y.1 * p y.2

omit [Fintype τ] [Fintype α] in
theorem law_nn (hq : ∀ t, 0 ≤ q t) (hp : ∀ x, 0 ≤ p x) (y : τ × α) :
    0 ≤ law q p y := mul_nonneg (hq _) (hp _)

theorem law_sum (hq : ∑ t, q t = 1) (hp : ∑ x, p x = 1) :
    ∑ y, law q p y = 1 := by
  simp only [Fintype.sum_prod_type,law,← Finset.mul_sum,hp,mul_one,hq]

theorem law_fst (hp : ∑ x, p x = 1) : marginal (law q p) Prod.fst = q := by
  funext t
  simp [marginal,Fintype.sum_prod_type,law,← Finset.mul_sum,hp]

theorem law_snd (hq : ∑ t, q t = 1) : marginal (law q p) Prod.snd = p := by
  funext x
  simp [marginal,Fintype.sum_prod_type,law,← Finset.sum_mul,hq]

omit [Fintype U] in
theorem law_row (g : τ × α → U) (t : τ) (u : U) :
    marginal (law q p) (fun y => (y.1,g y)) (t,u) =
      q t * marginal p (fun x => g (t,x)) u := by
  rw [marginal,Fintype.sum_prod_type,Finset.sum_eq_single t]
  · simp [law,marginal,Finset.mul_sum]
  · intro s _ hs
    simp [hs]
  · simp

theorem law_weighted (hp : ∑ x, p x = 1) (g : τ × α → U) :
    weighted (law q p) Prod.fst g =
      ∑ t, q t * finiteEntropy (marginal p (fun x => g (t,x))) := by
  rw [weighted,law_fst q p hp]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : q t = 0
  · simp [h]
  have he : conditional (law q p) Prod.fst g t = marginal p (fun x => g (t,x)) := by
    funext u
    rw [conditional,law_fst q p hp,law_row]
    exact mul_div_cancel_left₀ _ h
  rw [he]

end Report

end
end PaperMath.Bridge
