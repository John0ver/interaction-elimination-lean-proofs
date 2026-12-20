module

public import PaperMath.Common.TranscriptFactorization

/-! Relating forced finite prefixes to genuine stopped query trees. An actual
abandonment stops all observations. The unused forced continuation is integrated
out using its normalized law; it is never charged as an actual query. -/

@[expose] public section
namespace PaperMath
namespace Transcript
noncomputable section
open scoped Classical
namespace QueryTree
variable {ι β : Type*}

def expect (p : ι → ℝ) (world : ι → Bool) (tree : QueryTree ι β) (f : tree.Record → ℝ) : ℝ :=
  ∑ r, tree.recordMass p world r * f r

theorem expect_const (p : ι → ℝ) (world : ι → Bool) (tree : QueryTree ι β) (c : ℝ) :
    tree.expect p world (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, recordMass_sum, one_mul]

theorem expect_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (tree : QueryTree ι β) (f : tree.Record → ℝ) (hf : ∀ r, 0 ≤ f r) :
    0 ≤ tree.expect p world f :=
  Finset.sum_nonneg (fun r _ => mul_nonneg (recordMass_nonneg hp hp' world tree r) (hf r))

theorem expect_mono {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (tree : QueryTree ι β) {f g : tree.Record → ℝ} (hfg : ∀ r, f r ≤ g r) :
    tree.expect p world f ≤ tree.expect p world g :=
  Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hfg r) (recordMass_nonneg hp hp' world tree r))

theorem expect_terminal (p : ι → ℝ) (world : ι → Bool) (a : Option β)
    (f : (terminal a : QueryTree ι β).Record → ℝ) :
    (terminal a : QueryTree ι β).expect p world f = f PUnit.unit := by
  let : Unique (terminal a : QueryTree ι β).Record := inferInstanceAs (Unique PUnit)
  simp [expect, recordMass]
  rfl

theorem expect_query (p : ι → ℝ) (world : ι → Bool) (i : ι) (next : Bool → QueryTree ι β)
    (f : (query i next).Record → ℝ) :
    (query i next).expect p world f = ∑ b : Bool, responseMass (p i) (world i) b *
      (next b).expect p world (fun r => f ⟨b, r⟩) := by
  change (∑ r : (b : Bool) × (next b).Record,
    (responseMass (p i) (world i) r.1 * (next r.1).recordMass p world r.2) * f r) = _
  rw [Fintype.sum_sigma]
  simp only [expect, Finset.mul_sum, mul_assoc]

def failureProbability (p : ι → ℝ) (world : ι → Bool) (truth : β) (tree : QueryTree ι β) : ℝ :=
  tree.expect p world (fun r => if tree.answer r = some truth then 0 else 1)

theorem failureProbability_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (truth : β) (tree : QueryTree ι β) : 0 ≤ tree.failureProbability p world truth := by
  apply expect_nonneg hp hp'
  intro r
  split_ifs <;> norm_num

theorem failureProbability_terminal (p : ι → ℝ) (world : ι → Bool) (truth : β) (a : Option β) :
    (terminal a : QueryTree ι β).failureProbability p world truth = if a = some truth then 0 else 1 := by
  rw [failureProbability, expect_terminal]
  rfl

theorem failureProbability_query (p : ι → ℝ) (world : ι → Bool) (truth : β)
    (i : ι) (next : Bool → QueryTree ι β) :
    (query i next).failureProbability p world truth =
      ∑ b : Bool, responseMass (p i) (world i) b * (next b).failureProbability p world truth := by
  rw [failureProbability, expect_query]
  rfl

/-- Structural prefix agreement: a forced off-script rejection permits any
actual continuation; actual private abandonment is absorbing; retained chosen
answers and actual query branches agree. This is not a probability premise. -/
inductive PrefixRelated : QueryTree ι β → QueryTree ι β → Prop where
  | rejected (actual : QueryTree ι β) : PrefixRelated (terminal none) actual
  | abandoned (forced : QueryTree ι β) : PrefixRelated forced (terminal none)
  | submitted (b : β) : PrefixRelated (terminal (some b)) (terminal (some b))
  | queried (i : ι) (forced actual : Bool → QueryTree ι β)
      (h : ∀ b, PrefixRelated (forced b) (actual b)) : PrefixRelated (query i forced) (query i actual)

/-- The finite abandonment comparison behind B.15, on the actual stopped
execution tree. The density may encode arbitrary future-success correlations. -/
theorem PrefixRelated.failure_comparison {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (world : ι → Bool)
    (wrong truth : β) (hwrong : wrong ≠ truth) {forced actual : QueryTree ι β}
    (hrel : PrefixRelated forced actual) (f : forced.Record → ℝ)
    (hf1 : ∀ r, f r ≤ 1) (hfsupport : ∀ r, forced.answer r ≠ some wrong → f r = 0) :
    forced.expect p world f ≤ actual.failureProbability p world truth := by
  induction hrel with
  | rejected actual =>
    have hz : ∀ r, f r = 0 := fun r => hfsupport r (by simp [answer])
    have hfzero : f = fun _ => 0 := funext hz
    rw [hfzero, expect_const]
    exact failureProbability_nonneg hp hp' world truth actual
  | abandoned forced =>
    rw [failureProbability_terminal]
    simp only [reduceCtorEq, ite_false]
    calc
      _ ≤ forced.expect p world (fun _ => 1) := expect_mono hp hp' world forced hf1
      _ = 1 := expect_const _ _ _ _
  | submitted b =>
    rw [expect_terminal, failureProbability_terminal]
    by_cases hb : b = truth
    · have hbw : b ≠ wrong := by intro h; apply hwrong; exact h.symm.trans hb
      have hz := hfsupport PUnit.unit (by
        intro h
        change some b = some wrong at h
        exact hbw (Option.some.inj h))
      simp [hb, hz]
    · simpa [hb] using hf1 PUnit.unit
  | queried i forced actual hrel ih =>
    rw [expect_query, failureProbability_query]
    apply Finset.sum_le_sum
    intro b hb
    apply mul_le_mul_of_nonneg_left _ (responseMass_nonneg (hp i) (hp' i) _ _)
    exact ih b (fun r => f ⟨b, r⟩) (fun r => hf1 ⟨b, r⟩) (fun r hr => hfsupport ⟨b, r⟩ hr)

end QueryTree

section IndependentTapes
variable {ι β T U E : Type*} [Fintype U] [Fintype E]

/-- The genuine stopped records of the actual experiment, with both original
tapes retained. Each expert tape can induce its own actual query tree. -/
abbrev ActualRecord (actual : E → U → QueryTree ι β) :=
  (u : U) × (e : E) × (actual e u).Record

def actualRecordMass (agentMass : U → ℝ) (expertMass : E → ℝ) (p : ι → ℝ)
    (world : ι → Bool) (actual : E → U → QueryTree ι β) (r : ActualRecord actual) : ℝ :=
  agentMass r.1 * expertMass r.2.1 * (actual r.2.1 r.1).recordMass p world r.2.2

theorem actualRecordMass_sum {agentMass : U → ℝ} {expertMass : E → ℝ}
    (ha : ∑ u, agentMass u = 1) (he : ∑ e, expertMass e = 1)
    (p : ι → ℝ) (world : ι → Bool) (actual : E → U → QueryTree ι β) :
    ∑ r : ActualRecord actual, actualRecordMass agentMass expertMass p world actual r = 1 := by
  simp only [actualRecordMass, Fintype.sum_sigma, ← Finset.mul_sum,
    QueryTree.recordMass_sum, mul_one, he, ha]

omit [Fintype U] [Fintype E] in
theorem actualRecordMass_nonneg {agentMass : U → ℝ} {expertMass : E → ℝ} {p : ι → ℝ}
    (ha : ∀ u, 0 ≤ agentMass u) (he : ∀ e, 0 ≤ expertMass e)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (actual : E → U → QueryTree ι β) (r : ActualRecord actual) :
    0 ≤ actualRecordMass agentMass expertMass p world actual r :=
  mul_nonneg (mul_nonneg (ha _) (he _)) (QueryTree.recordMass_nonneg hp hp' world _ _)

def actualFailureProbability (agentMass : U → ℝ) (expertMass : E → ℝ) (p : ι → ℝ)
    (world : ι → Bool) (truth : β) (actual : E → U → QueryTree ι β) : ℝ :=
  ∑ r : ActualRecord actual, actualRecordMass agentMass expertMass p world actual r *
    if (actual r.2.1 r.1).answer r.2.2 = some truth then 0 else 1

theorem actualFailureProbability_eq (agentMass : U → ℝ) (expertMass : E → ℝ) (p : ι → ℝ)
    (world : ι → Bool) (truth : β) (actual : E → U → QueryTree ι β) :
    actualFailureProbability agentMass expertMass p world truth actual =
      ∑ u, agentMass u * ∑ e, expertMass e * (actual e u).failureProbability p world truth := by
  simp only [actualFailureProbability, actualRecordMass, Fintype.sum_sigma,
    QueryTree.failureProbability, QueryTree.expect, Finset.mul_sum, mul_assoc]

omit [Fintype U] in
theorem expert_pruning_comparison {expertMass : E → ℝ} {p : ι → ℝ}
    (he : ∀ e, 0 ≤ expertMass e) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (compatible : T → E → Bool) (t : T)
    (wrong truth : β) (hwrong : wrong ≠ truth) (forced : QueryTree ι β) (actual : E → QueryTree ι β)
    (hrel : ∀ e, compatible t e = true → QueryTree.PrefixRelated forced (actual e))
    (f : forced.Record → ℝ) (hf1 : ∀ r, f r ≤ 1)
    (hfsupport : ∀ r, forced.answer r ≠ some wrong → f r = 0) :
    FiniteScript.alpha expertMass compatible t * forced.expect p world f ≤
      ∑ e, expertMass e * (actual e).failureProbability p world truth := by
  rw [FiniteScript.alpha, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he'
  cases hc : compatible t e
  · simp only [Bool.false_eq_true, ite_false, mul_zero, zero_mul]
    exact mul_nonneg (he e) (QueryTree.failureProbability_nonneg hp hp' world truth (actual e))
  · simp only [ite_true, mul_one]
    exact mul_le_mul_of_nonneg_left
      ((hrel e hc).failure_comparison hp hp' world wrong truth hwrong f hf1 hfsupport) (he e)

omit [Fintype E] in
theorem retained_density_eq_tape_expect (agentMass : U → ℝ) (p : ι → ℝ)
    (world : ι → Bool) (trees : U → QueryTree ι β) (wrong : β)
    (f : AgentRecord trees → ℝ)
    (hfsupport : ∀ r, (trees r.1).answer r.2 ≠ some wrong → f r = 0) :
    (∑ r, f r * retainedMass agentMass p world trees r) =
      ∑ u, agentMass u * (trees u).expect p world (fun r => f ⟨u, r⟩) := by
  calc
    _ = ∑ r, f r * agentRecordMass agentMass p world trees r := by
      apply Finset.sum_congr rfl
      intro r hr
      by_cases ha : (trees r.1).answer r.2 = none
      · have hfzero := hfsupport r (by simp [ha])
        simp [hfzero]
      · simp [retainedMass, ha]
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [QueryTree.expect, Finset.mul_sum, agentRecordMass]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro r hr
      ring

/-- B.15 integrated over both independent original tapes, using genuine actual
stopped records and allowing arbitrary off-script continuations and abandonment. -/
theorem independent_tapes_failure_comparison {agentMass : U → ℝ} {expertMass : E → ℝ} {p : ι → ℝ}
    (ha : ∀ u, 0 ≤ agentMass u) (he : ∀ e, 0 ≤ expertMass e)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (compatible : T → E → Bool) (t : T)
    (wrong truth : β) (hwrong : wrong ≠ truth) (forced : U → QueryTree ι β) (actual : E → U → QueryTree ι β)
    (hrel : ∀ e u, compatible t e = true → QueryTree.PrefixRelated (forced u) (actual e u))
    (f : AgentRecord forced → ℝ) (hf1 : ∀ r, f r ≤ 1)
    (hfsupport : ∀ r, (forced r.1).answer r.2 ≠ some wrong → f r = 0) :
    FiniteScript.alpha expertMass compatible t * (∑ r, f r * retainedMass agentMass p world forced r) ≤
      actualFailureProbability agentMass expertMass p world truth actual := by
  rw [retained_density_eq_tape_expect agentMass p world forced wrong f hfsupport,
    actualFailureProbability_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  have h := expert_pruning_comparison he hp hp' world compatible t wrong truth hwrong
    (forced u) (fun e => actual e u) (fun e h => hrel e u h) (fun r => f ⟨u, r⟩)
    (fun r => hf1 ⟨u, r⟩) (fun r h => hfsupport ⟨u, r⟩ h)
  have hm := mul_le_mul_of_nonneg_left h (ha u)
  simpa only [mul_assoc, mul_left_comm] using hm

end IndependentTapes
end
end Transcript
end PaperMath
