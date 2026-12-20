module

public import PaperMath.Common.StartNumerics
public import PaperMath.Common.MinorityEntropy

/-! B.49–B.51. Linearize the same Jensen estimate at an arbitrary parameter before taking any limits. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

/-- Truth was submitted at the target. -/
def correct (v : β) : Option (PrefixTrace ι β) → ℝ
  | some (.chosen u _ _) => if u = v then 1 else 0
  | _ => 0

/-- No new paid symbol occurs on this successful branch. -/
def free (v : β) (H : History β) : Option (PrefixTrace ι β) → ℝ
  | some (.chosen u K _) => if u = v ∧ K = H then 1 else 0
  | _ => 0

/-- Calls to the current block on the part of success with no new payment. -/
def used (D : ι → Bool) (v : β) (H : History β) : Option (PrefixTrace ι β) → ℝ
  | some (.chosen u K o) => if u = v ∧ K = H then tally D o else 0
  | _ => 0

theorem tangent (t : ℝ) (n : ℕ) :
    1 + t ≤ Real.exp t * (1/7:ℝ)^n + Real.log 7 * n := by
  have h := Real.add_one_le_exp (t - (n : ℝ) * Real.log 7)
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 7)] at h
  rw [one_div,inv_pow,← div_eq_mul_inv]
  linarith

theorem leaf (t : ℝ) (D : ι → Bool) (v : β) (H : History β)
    (w : Option (PrefixTrace ι β)) :
    (1 + t) * free v H w ≤ Real.exp t *
      Transcript.Protocol.retained D (fun K => K = H) v w + Real.log 7 * used D v H w := by
  cases w with
  | none => simp [free,Transcript.Protocol.retained,used]
  | some w =>
    cases w with
    | pending => simp [free,Transcript.Protocol.retained,used]
    | chosen u K o =>
      simp only [free,Transcript.Protocol.retained,used]
      split
      · simpa only [mul_one] using tangent t (tally D o)
      · simp

theorem tree (t : ℝ) (D : ι → Bool) (v : β) (H : History β)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (x : ι → Bool) (T : QueryTree ι (PrefixTrace ι β)) :
    (1 + t) * T.mean p x (free v H) ≤ Real.exp t *
      T.mean p x (Transcript.Protocol.retained D (fun K => K = H) v) +
      Real.log 7 * T.mean p x (used D v H) := by
  induction T with
  | terminal a => simp only [mean_terminal]; exact leaf t D v H a
  | query i f ih =>
    simp only [mean_query, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    have h := mul_le_mul_of_nonneg_left (ih b) (responseMass_nonneg (hp i) (hp' i) (x i) b)
    linarith only [h]

theorem free_le (v : β) (H : History β) (w : Option (PrefixTrace ι β)) : free v H w ≤ 1 := by
  cases w with
  | none => simp [free]
  | some w =>
    cases w with
    | pending => simp [free]
    | chosen u K o => simp only [free]; split <;> norm_num

theorem used_nonneg (D : ι → Bool) (v : β) (H : History β)
    (w : Option (PrefixTrace ι β)) : 0 ≤ used D v H w := by
  cases w with
  | none => simp [used]
  | some w =>
    cases w with
    | pending => simp [used]
    | chosen u K o => simp only [used]; split <;> positivity

end ViewTest

end
end PaperMath.Bridge
