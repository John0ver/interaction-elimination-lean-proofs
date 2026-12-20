module

public import PaperMath.Appendix.C1

/-! C.1. A likelihood product over the rationals yields the identical stopped value after taking the exponential, and exactly the same duration. -/
@[expose] public section
namespace PaperMath.CandidateVerifier.Exact
noncomputable section
open scoped Classical
open BSC FiniteStopping CandidateTrials FiniteProductLaw 


/-- Factors of the likelihood ratio, opposite bit against matching bit. -/
def factor (p : ℚ) (b : Bool) : ℚ := if b then (1-p)/p else p/(1-p)

theorem step_exp (p : ℚ) (hp : (1:ℝ)/8 ≤ p) (hp' : (p:ℝ) ≤ 3/8) (b : Bool) :
    Real.exp (step (p:ℝ) b) = (factor p b : ℝ) := by
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < 1 - (p:ℝ) := by linarith
  cases b <;> simp [step,logOdds,factor,Real.exp_neg,Real.exp_log (div_pos h1 h0),
    inv_div]

theorem upper_iff (T : ℕ) (hT : 1 ≤ T) (u : ℚ) (s : ℝ) (he : Real.exp s = (u:ℝ)) :
    Real.log (10 * (T:ℝ)) ≤ s ↔ (10:ℚ) * T ≤ u := by
  rw [← Real.exp_le_exp,Real.exp_log (by positivity),he]
  norm_cast

theorem lower_iff (u : ℚ) (s : ℝ) (he : Real.exp s = (u:ℝ)) :
    s ≤ - Real.log 16 ↔ u ≤ 1/16 := by
  rw [← Real.exp_le_exp,Real.exp_neg,Real.exp_log (by norm_num),he,← one_div]
  simpa using (Rat.cast_le (K := ℝ) (p := u) (q := 1/16))

theorem interval_iff (T : ℕ) (hT : 1 ≤ T) (u : ℚ) (s : ℝ) (he : Real.exp s = (u:ℝ)) :
    continues (Real.log (10 * (T:ℝ))) (Real.log 16) s ↔ 1/16 < u ∧ u < 10 * T := by
  simp only [continues,← not_le,lower_iff u s he,upper_iff T hT u s he]

/-- The two coordinates retain the likelihood and the number of reads
made up to the first exit, including an exit on the last response. -/
def exitRatio (p : ℚ) (T : ℕ) : (N : ℕ) → (Fin N → Bool) → ℚ → ℚ × ℕ
  | 0, _, u => (u,0)
  | N+1,w,u => if 1/16 < u ∧ u < 10 * T then
      let v := exitRatio p T N (Fin.tail w) (u * factor p (w 0))
      (v.1,1+v.2)
    else (u,0)

theorem exit_eq (p : ℚ) (hp : (1:ℝ)/8 ≤ p) (hp' : (p:ℝ) ≤ 3/8)
    (T : ℕ) (hT : 1 ≤ T) (N : ℕ) (w : Fin N → Bool) (u : ℚ) (s : ℝ)
    (he : Real.exp s = (u:ℝ)) :
    Real.exp (stoppedValue (step p) (Real.log (10 * (T:ℝ))) (Real.log 16) N w s) =
      ((exitRatio p T N w u).1:ℝ) ∧
    stoppedDuration (step p) (Real.log (10 * (T:ℝ))) (Real.log 16) N w s =
      (exitRatio p T N w u).2 := by
  induction N generalizing u s with
  | zero => exact ⟨he,rfl⟩
  | succ N ih =>
    have hh : Real.exp (s + step p (w 0)) = ((u * factor p (w 0) : ℚ):ℝ) := by
      rw [Real.exp_add,he,step_exp p hp hp',Rat.cast_mul]
    simp only [stoppedValue,stoppedDuration,exitRatio,interval_iff T hT u s he]
    split
    · obtain ⟨h1,h2⟩ := ih (Fin.tail w) _ _ hh
      exact ⟨h1,congrArg (1 + ·) h2⟩
    · exact ⟨he,rfl⟩

end
end PaperMath.CandidateVerifier.Exact
