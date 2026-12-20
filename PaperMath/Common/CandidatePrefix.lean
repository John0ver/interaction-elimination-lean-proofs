module

public import PaperMath.Common.CandidateHistory

/-! C.1. Exact relative likelihood of each prefix and conditional martingale identities for likelihood, reciprocal and centered increments. -/
@[expose] public section
namespace PaperMath.CandidateVerifier.Exact
noncomputable section
open scoped Classical
open BSC FiniteStopping CandidateTrials FiniteProductLaw 


def score (p : ℝ) {n : ℕ} (u : Fin n → Bool) := ∑ i, step p (u i)

theorem increment {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : Bool) :
    Real.exp (step p b) = oppositeWeight p b / matchingWeight p b := by
  have h1 := sub_pos.mpr hp'
  cases b <;> simp [step,logOdds,matchingWeight,oppositeWeight,Real.exp_neg,
    Real.exp_log (div_pos h1 hp),inv_div]

theorem path_score {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n : ℕ} (u : Fin n → Bool) :
    Real.exp (score p u) = weight (oppositeWeight p) u / weight (matchingWeight p) u ∧
    score p u = Real.log (weight (oppositeWeight p) u / weight (matchingWeight p) u) := by
  have h : Real.exp (score p u) = weight (oppositeWeight p) u / weight (matchingWeight p) u := by
    simp only [score,Real.exp_sum,increment hp hp',Finset.prod_div_distrib,weight]
  exact ⟨h,by rw [← h,Real.log_exp]⟩

theorem extend {p : ℝ} {n : ℕ} (u : Fin n → Bool) (b : Bool) :
    score p (Fin.snoc u b) = score p u + step p b := by
  simp [score,Fin.sum_univ_castSucc]

/-- The two martingale identities conditional on each finite observed
prefix. The fresh outcome is drawn under the corresponding true bit. -/
theorem martingale {p : ℝ} (hp : 0 < p) (hp' : p < 1) {n : ℕ} (u : Fin n → Bool) :
    (∑ b, matchingWeight p b * Real.exp (score p (Fin.snoc u b))) = Real.exp (score p u) ∧
    (∑ b, oppositeWeight p b * Real.exp (-score p (Fin.snoc u b))) = Real.exp (-score p u) := by
  obtain ⟨ha,hb⟩ := likelihood_mean_one hp hp'
  constructor
  · simp only [extend,Real.exp_add,mul_left_comm (matchingWeight p _) (Real.exp (score p u)),
      ← Finset.mul_sum,ha,mul_one]
  · simp only [extend,neg_add,Real.exp_add,
      mul_left_comm (oppositeWeight p _) (Real.exp (-score p u)),← Finset.mul_sum,hb,mul_one]

/-- The compensated additive statistic has the corresponding martingale
property under either law. -/
theorem centered {p : ℝ} (hp : 0 < p) (hp' : p < 1) {n : ℕ} (u : Fin n → Bool) :
    (∑ b, matchingWeight p b * (score p (Fin.snoc u b) - (n+1:ℝ)*matchingMean p)) =
      score p u - n * matchingMean p ∧
    (∑ b, oppositeWeight p b * (score p (Fin.snoc u b) - (n+1:ℝ)*oppositeMean p)) =
      score p u - n * oppositeMean p := by
  have hw := response_weights hp.le hp'.le
  simp only [extend,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,hw.2.1,hw.2.2.2,matching_step_mean,opposite_step_mean]
  constructor <;> ring

end
end PaperMath.CandidateVerifier.Exact
