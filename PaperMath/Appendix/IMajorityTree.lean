module

public import PaperMath.Appendix.IMajoritySimulation
public import PaperMath.Common.TranscriptLikelihood

/-! Appendix I.3 for arbitrary finite adaptive decision trees, including early
termination. Records consist of the actual fresh response values; no finite
state encoding, predetermined coordinate schedule, or fixed path is assumed. -/
@[expose] public section
namespace PaperMath.MajoritySimulation.Tree
noncomputable section
open scoped Classical
open BSC Transcript
variable {ι β : Type*}

def depth : QueryTree ι β → ℕ
  | .terminal _ => 0
  | .query _ next => 1 + max (depth (next false)) (depth (next true))

theorem child_depth_le (next : Bool → QueryTree ι β) (b : Bool) :
    depth (next b) ≤ max (depth (next false)) (depth (next true)) := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

def Record (n : ℕ) : QueryTree ι β → Type
  | .terminal _ => PUnit
  | .query _ next => (responses : Fin n → Bool) × Record n (next (majorityBit responses))

@[instance_reducible] def recordFintype (n : ℕ) : (t : QueryTree ι β) → Fintype (Record n t)
  | .terminal _ => inferInstanceAs (Fintype PUnit)
  | .query _ next => by
    letI : ∀ r : Fin n → Bool, Fintype (Record n (next (majorityBit r))) :=
      fun r => recordFintype n (next (majorityBit r))
    exact inferInstanceAs (Fintype ((r : Fin n → Bool) × Record n (next (majorityBit r))))

instance (n : ℕ) (t : QueryTree ι β) : Fintype (Record n t) := recordFintype n t

def exactAnswer (x : ι → Bool) : QueryTree ι β → Option β
  | .terminal a => a
  | .query i next => exactAnswer x (next (x i))

def answer (n : ℕ) : (t : QueryTree ι β) → Record n t → Option β
  | .terminal a, _ => a
  | .query _ next, r => answer n (next (majorityBit r.1)) r.2

def calls (n : ℕ) : (t : QueryTree ι β) → Record n t → ℕ
  | .terminal _, _ => 0
  | .query _ next, r => n + calls n (next (majorityBit r.1)) r.2

def agrees (x : ι → Bool) (n : ℕ) : (t : QueryTree ι β) → Record n t → Prop
  | .terminal _, _ => True
  | .query i next, r => majorityBit r.1 = x i ∧ agrees x n (next (majorityBit r.1)) r.2

def mass (p : ι → ℝ) (x : ι → Bool) (n : ℕ) : (t : QueryTree ι β) → Record n t → ℝ
  | .terminal _, _ => 1
  | .query i next, r => bitObservationLaw (p i) (x i) n r.1 *
      mass p x n (next (majorityBit r.1)) r.2

theorem calls_le (n : ℕ) (t : QueryTree ι β) (r : Record n t) :
    calls n t r ≤ depth t * n := by
  induction t with
  | terminal a => simp [calls, depth]
  | query i next ih =>
    have h := Nat.mul_le_mul_right n (child_depth_le next (majorityBit r.1))
    have hi := ih (majorityBit r.1) r.2
    simp only [calls, depth, Nat.add_mul, Nat.one_mul]
    omega

theorem answer_eq_of_agrees (x : ι → Bool) (n : ℕ) (t : QueryTree ι β)
    (r : Record n t) (h : agrees x n t r) : answer n t r = exactAnswer x t := by
  induction t with
  | terminal a => rfl
  | query i next ih =>
    have hh := ih (majorityBit r.1) r.2 h.2
    simpa only [answer, exactAnswer, h.1] using hh

theorem mass_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (x : ι → Bool) (n : ℕ) (t : QueryTree ι β) (r : Record n t) : 0 ≤ mass p x n t r := by
  induction t with
  | terminal a => norm_num [mass]
  | query i next ih =>
    exact mul_nonneg (bitObservationLaw_nonneg (hp i) (hp' i) _ _ _) (ih _ r.2)

theorem mass_sum (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (x : ι → Bool) (n : ℕ) (t : QueryTree ι β) : ∑ r : Record n t, mass p x n t r = 1 := by
  induction t with
  | terminal a =>
    let : Unique (Record n (.terminal a : QueryTree ι β)) := inferInstanceAs (Unique PUnit)
    simp [mass]
  | query i next ih =>
    change (∑ r : (responses : Fin n → Bool) × Record n (next (majorityBit responses)),
      bitObservationLaw (p i) (x i) n r.1 * mass p x n (next (majorityBit r.1)) r.2) = 1
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact bitObservationLaw_sum (hp i) (hp' i) _ _

theorem path_error (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 3/8)
    (x : ι → Bool) (n : ℕ) (hn : 0 < n) (t : QueryTree ι β) :
    (∑ r : Record n t, mass p x n t r * if agrees x n t r then 0 else 1) ≤
      (depth t : ℝ) * Real.exp (-(n : ℝ) / 32) := by
  induction t with
  | terminal a => simp [mass, agrees, depth]
  | query i next ih =>
    let e := Real.exp (-(n : ℝ) / 32)
    have he : 0 ≤ e := (Real.exp_pos _).le
    have hp1 : ∀ i, p i ≤ 1 := fun i => by linarith [hp' i]
    have hb : (∑ responses, bitObservationLaw (p i) (x i) n responses *
        if majorityBit responses ≠ x i then 1 else 0) ≤ e :=
      bitObservationLaw_majority_error (hp i) (hp' i) _ n hn
    have hsum : (∑ r : Record n (.query i next), mass p x n (.query i next) r *
        if agrees x n (.query i next) r then 0 else 1) ≤
        (∑ responses, bitObservationLaw (p i) (x i) n responses *
          if majorityBit responses ≠ x i then 1 else 0) +
          (max (depth (next false)) (depth (next true)) : ℕ) * e := by
      change (∑ r : (responses : Fin n → Bool) × Record n (next (majorityBit responses)),
        mass p x n (.query i next) r * if agrees x n (.query i next) r then 0 else 1) ≤ _
      simp only [mass, agrees]
      rw [Fintype.sum_sigma]
      have hc (responses : Fin n → Bool) :
          (∑ r : Record n (next (majorityBit responses)),
            (bitObservationLaw (p i) (x i) n responses * mass p x n (next (majorityBit responses)) r) *
            if majorityBit responses = x i ∧ agrees x n (next (majorityBit responses)) r then 0 else 1) ≤
          bitObservationLaw (p i) (x i) n responses *
            ((if majorityBit responses ≠ x i then 1 else 0) +
            (max (depth (next false)) (depth (next true)) : ℕ) * e) := by
        have hw := bitObservationLaw_nonneg (hp i) (hp1 i) (x i) n responses
        have hdepth : (depth (next (majorityBit responses)) : ℝ) ≤
            (max (depth (next false)) (depth (next true)) : ℕ) := by
          exact_mod_cast child_depth_le next (majorityBit responses)
        have hchild := (ih (majorityBit responses)).trans
          (mul_le_mul_of_nonneg_right hdepth he)
        by_cases h : majorityBit responses = x i
        · simp only [h, true_and, ne_eq, not_true_eq_false, ite_false, zero_add]
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hchild hw
        · simp only [h, false_and, ite_false, ne_eq, not_false_eq_true, ite_true, mul_one]
          rw [← Finset.mul_sum, mass_sum p hp hp1, mul_one]
          exact le_mul_of_one_le_right hw (by
            have hm : (0 : ℝ) ≤ (max (depth (next false)) (depth (next true)) : ℕ) * e :=
              mul_nonneg (Nat.cast_nonneg _) he
            linarith)
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hc r)
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        bitObservationLaw_sum (hp i) (hp1 i), one_mul] at hh
      refine le_trans ?_ hh
      apply Finset.sum_le_sum
      intro responses _
      apply Finset.sum_le_sum
      intro r _
      have ite_same (P : Prop) (d d' : Decidable P) :
          @ite ℝ P d 0 1 = @ite ℝ P d' 0 1 := by rw [Subsingleton.elim d d']
      apply le_of_eq
      exact congrArg (fun c : ℝ => bitObservationLaw (p i) (x i) n responses *
        mass p x n (next (majorityBit responses)) r * c) (ite_same _ _ _)
    have hd := (hsum.trans (add_le_add hb (le_refl _)))
    simpa only [depth, Nat.cast_add, Nat.cast_one, add_mul, one_mul, e] using hd

/-- The source's fixed-depth simulation, for every bounded decision tree.
Actual responses determine the path and answer, and every path has at most
the stated natural-number observation count. Early leaves require no calls. -/
theorem appendix_I3_tree (q : ℕ) (hq : 1 ≤ q) (t : QueryTree ι β) (hdepth : depth t ≤ q)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 3/8)
    (delta : ℝ) (hd : 0 < delta) (hd' : delta ≤ 1/8) :
    ∃ n : ℕ,
      (q * n : ℝ) ≤ 1024 * (q : ℝ) * Real.log ((q : ℝ)/delta) ∧
      (∀ r : Record n t, calls n t r ≤ q*n) ∧
      ∀ x : ι → Bool,
        (∀ r, 0 ≤ mass p x n t r) ∧
        (∑ r, mass p x n t r = 1) ∧
        (∑ r, mass p x n t r * if agrees x n t r then 0 else 1) ≤ delta := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ha : (2 : ℝ) ≤ (q : ℝ)/delta := (le_div_iff₀ hd).mpr (by linarith)
  let n := C2.majoritySamples ((q : ℝ)/delta)
  have hn : 0 < n := C2.majoritySamples_pos _
  have hnlog := C2.majoritySamples_le_log ha
  have he := C2.majoritySamples_error (show 1 ≤ (q : ℝ)/delta by linarith)
  have hprob : (q : ℝ)*Real.exp (-(n : ℝ)/32) ≤ delta := by
    have hh := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ q)
    have hc : (q : ℝ)*(1/((q : ℝ)/delta)) = delta := by field_simp
    exact hh.trans_eq hc
  refine ⟨n, ?_, fun r => (calls_le n t r).trans (Nat.mul_le_mul_right n hdepth), ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hnlog (by positivity : (0 : ℝ) ≤ q)
    nlinarith
  · intro x
    refine ⟨mass_nonneg p hp (fun i => by linarith [hp' i]) x n t,
      mass_sum p hp (fun i => by linarith [hp' i]) x n t, ?_⟩
    exact (path_error p hp hp' x n hn t).trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hdepth) (Real.exp_pos _).le).trans hprob)

end
end PaperMath.MajoritySimulation.Tree
