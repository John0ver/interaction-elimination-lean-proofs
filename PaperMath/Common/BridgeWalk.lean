module

public import PaperMath.Common.BridgeWord

/-! The capped BSC test is an actual stopping policy. No response beyond the first boundary crossing is requested, and no unused response is charged. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol BSC CandidateVerifier FiniteStopping FiniteProductLaw
variable {ι : Type*}

namespace Program

def mismatch (z : ι → ZMod 2) (i : ι) : Program ι Bool :=
  (read i).map fun b => Bool.xor b (observedBits z i)

theorem mismatch_eval (p : ι → ℝ) (x z : ι → ZMod 2) (i : ι) (f : Bool → ℕ → ℝ) :
    (mismatch z i).eval p (observedBits x) f =
      ∑ b, responseLaw p x z i b * f b 1 := by
  rw [mismatch,map_eval,read_eval]
  simp only [responseLaw,← observedBits_eq_iff x z i]
  cases observedBits x i <;> cases observedBits z i <;>
    simp [responseMass,matchingWeight,oppositeWeight] <;> ring

def walk (p : ι → ℝ) (z : ι → ZMod 2) (i : ι) (A B : ℝ) :
    ℕ → ℝ → Program ι Bool
  | 0, y => pure (decide (A ≤ y))
  | n+1, y => if continues A B y then
      (mismatch z i).chain fun b => walk p z i A B n (y + step (p i) b)
    else pure (decide (A ≤ y))

theorem walk_eval (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x z : ι → ZMod 2) (i : ι) (A B : ℝ) (n : ℕ) (y : ℝ) (f : Bool → ℕ → ℝ) :
    (walk p z i A B n y).eval p (observedBits x) f =
    expect (responseLaw p x z i) (fun w : Fin n → Bool =>
      f (decide (A ≤ stoppedValue (step (p i)) A B n w y))
        (stoppedDuration (step (p i)) A B n w y)) := by
  induction n generalizing y f with
  | zero => rw [walk,pure_eval,expect_zero_length]; rfl
  | succ n ih =>
    by_cases hc : continues A B y
    · rw [walk,ite_eq_left hc,chain_eval,mismatch_eval,expect_succ]
      apply Finset.sum_congr rfl
      intro b _
      rw [ih]
      congr 2
      funext w
      simp [stoppedValue,stoppedDuration,hc,add_comm 1]
    · simp only [walk,ite_eq_right hc,pure_eval,stoppedValue,stoppedDuration,
        expect_const (responseLaw_sum p hp x z i)]

variable [Fintype ι]

def trial (q p : ι → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (z : ι → ZMod 2) (T : ℕ) : Program ι Bool :=
  (sample (Mix.pack q hn hs id)).chain fun i =>
    walk p z i (Real.log (10 * (T : ℝ))) (Real.log 16) (bitTestCap T) 0

def duration (p : ι → ℝ) (T : ℕ) (u : Trial ι T) :=
  stoppedDuration (step (p u.1)) (Real.log (10 * (T:ℝ))) (Real.log 16) (bitTestCap T) u.2 0

theorem trial_eval (q p : ι → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (x z : ι → ZMod 2) (T : ℕ) (f : Bool → ℕ → ℝ) :
    (trial q p hn hs z T).eval p (observedBits x) f =
      ∑ u, trialLaw q p x z T u * f (trialReject p T u) (duration p T u) := by
  rw [trial,chain_eval,sample_eval,Mix.avg_pack,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [id_eq,walk_eval p hp,expect,Finset.mul_sum,trialLaw,
    CandidateTrials.mixtureWeight,pathLaw,mul_assoc,trialReject,duration,add_zero]

end Program

end
end PaperMath.Bridge
