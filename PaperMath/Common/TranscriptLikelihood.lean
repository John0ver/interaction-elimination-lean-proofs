module

public import PaperMath.Common.BSCNumerics
public import Mathlib.Data.Fintype.Sigma

/-! Actual finite adaptive response records for the finite-cylinder step of B.2.
The query tree can branch on every preceding response; no fixed query schedule
or independence of the selected coordinates is assumed. -/

@[expose] public section
namespace PaperMath
namespace Transcript
noncomputable section
open scoped Classical

/-- A finite forced-agent experiment. `none` is a rejected/abandoned record;
`some b` is the chosen submission, retained before its publication. -/
inductive QueryTree (ι β : Type*) where
  | terminal (answer : Option β) : QueryTree ι β
  | query (coordinate : ι) (next : Bool → QueryTree ι β) : QueryTree ι β

namespace QueryTree
variable {ι β : Type*}

/-- Response-value records, including the terminal record. -/
def Record : QueryTree ι β → Type
  | terminal _ => PUnit
  | query _ next => (b : Bool) × Record (next b)

@[instance_reducible] def recordFintype : (tree : QueryTree ι β) → Fintype tree.Record
  | terminal _ => inferInstanceAs (Fintype PUnit)
  | query _ next => by
      letI : ∀ b, Fintype (next b).Record := fun b => recordFintype (next b)
      exact inferInstanceAs (Fintype ((b : Bool) × Record (next b)))

instance (tree : QueryTree ι β) : Fintype tree.Record := recordFintype tree

def answer : (tree : QueryTree ι β) → tree.Record → Option β
  | terminal a, _ => a
  | query _ next, r => answer (next r.1) r.2

def calls : (tree : QueryTree ι β) → tree.Record → ℕ
  | terminal _, _ => 0
  | query _ next, r => 1 + calls (next r.1) r.2

def coordinateCalls (i : ι) : (tree : QueryTree ι β) → tree.Record → ℕ
  | terminal _, _ => 0
  | query j next, r => (if j = i then 1 else 0) + coordinateCalls i (next r.1) r.2

def differingCalls (x y : ι → Bool) : (tree : QueryTree ι β) → tree.Record → ℕ
  | terminal _, _ => 0
  | query i next, r => (if x i = y i then 0 else 1) + differingCalls x y (next r.1) r.2

/-- A structural restriction on the coordinates a tree may query. -/
def Uses (allowed : ι → Prop) : QueryTree ι β → Prop
  | terminal _ => True
  | query i next => allowed i ∧ ∀ b, Uses allowed (next b)

theorem Uses.mono {P Q : ι → Prop} {tree : QueryTree ι β}
    (h : Uses P tree) (hpq : ∀ i, P i → Q i) : Uses Q tree := by
  induction tree with
  | terminal a => trivial
  | query i next ih => exact ⟨hpq i h.1, fun b => ih b (h.2 b)⟩

theorem coordinateCalls_zero_of_unused (i : ι) {tree : QueryTree ι β}
    (h : Uses (fun j => j ≠ i) tree) (r : tree.Record) : coordinateCalls i tree r = 0 := by
  induction tree with
  | terminal a => rfl
  | query j next ih => simp [coordinateCalls, h.1, ih r.1 (h.2 r.1)]

end QueryTree

def responseMass (p : ℝ) (truth response : Bool) : ℝ :=
  if response = truth then 1 - p else p

theorem responseMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t b : Bool) :
    0 ≤ responseMass p t b := by unfold responseMass; split_ifs <;> linarith

theorem responseMass_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (t b : Bool) :
    0 < responseMass p t b := by unfold responseMass; split_ifs <;> linarith

theorem responseMass_sum (p : ℝ) (t : Bool) : ∑ b : Bool, responseMass p t b = 1 := by
  cases t <;> simp [responseMass]

theorem responseMass_likelihood {p : ℝ} (hp : 1 / 8 ≤ p) (hp' : p ≤ 3 / 8)
    (x y b : Bool) :
    (1 / 7 : ℝ) ^ (if x = y then 0 else 1 : ℕ) * responseMass p x b ≤ responseMass p y b := by
  cases x <;> cases y <;> cases b <;> norm_num [responseMass] <;> linarith

namespace QueryTree
variable {ι β : Type*}

/-- The genuine BSC law on the response records of this adaptive tree. -/
def recordMass (p : ι → ℝ) (world : ι → Bool) : (tree : QueryTree ι β) → tree.Record → ℝ
  | terminal _, _ => 1
  | query i next, r => responseMass (p i) (world i) r.1 * recordMass p world (next r.1) r.2

theorem recordMass_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (tree : QueryTree ι β) (r : tree.Record) : 0 ≤ recordMass p world tree r := by
  induction tree with
  | terminal a => simp [recordMass]
  | query i next ih => exact mul_nonneg (responseMass_nonneg (hp i) (hp' i) _ _) (ih r.1 r.2)

theorem recordMass_pos {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1)
    (world : ι → Bool) (tree : QueryTree ι β) (r : tree.Record) : 0 < recordMass p world tree r := by
  induction tree with
  | terminal a => simp [recordMass]
  | query i next ih => exact mul_pos (responseMass_pos (hp i) (hp' i) _ _) (ih r.1 r.2)

theorem recordMass_sum (p : ι → ℝ) (world : ι → Bool) (tree : QueryTree ι β) :
    ∑ r : tree.Record, recordMass p world tree r = 1 := by
  induction tree with
  | terminal a =>
    let : Unique (terminal a : QueryTree ι β).Record := inferInstanceAs (Unique PUnit)
    simp [recordMass]
  | query i next ih =>
    change (∑ r : (b : Bool) × (next b).Record,
      responseMass (p i) (world i) r.1 * recordMass p world (next r.1) r.2) = 1
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, ih, mul_one, responseMass_sum]

theorem differingCalls_le_calls (x y : ι → Bool) (tree : QueryTree ι β) (r : tree.Record) :
    differingCalls x y tree r ≤ calls tree r := by
  induction tree with
  | terminal a => simp [differingCalls, calls]
  | query i next ih =>
    simp only [differingCalls, calls]
    have h := ih r.1 r.2
    split_ifs <;> omega

/-- A pathwise likelihood bound for adaptively selected queries, before summing
records or imposing future-success restrictions. -/
theorem recordMass_likelihood {p : ι → ℝ} (hp : ∀ i, 1 / 8 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (x y : ι → Bool) (tree : QueryTree ι β) (r : tree.Record) :
    (1 / 7 : ℝ) ^ differingCalls x y tree r * recordMass p x tree r ≤ recordMass p y tree r := by
  have hp0 : ∀ i, 0 ≤ p i := by intro i; linarith [hp i]
  have hp1 : ∀ i, p i ≤ 1 := by intro i; linarith [hp' i]
  induction tree with
  | terminal a => simp [differingCalls, recordMass]
  | query i next ih =>
    have hstep := responseMass_likelihood (hp i) (hp' i) (x i) (y i) r.1
    have htail := ih r.1 r.2
    have hm := mul_le_mul hstep htail
      (mul_nonneg (by positivity) (recordMass_nonneg hp0 hp1 x _ _))
      (responseMass_nonneg (hp0 i) (hp1 i) _ _)
    simpa only [recordMass, differingCalls, pow_add, mul_assoc, mul_left_comm, mul_comm] using hm

theorem differingCalls_eq_sum [Fintype ι] (x y : ι → Bool)
    (tree : QueryTree ι β) (r : tree.Record) :
    differingCalls x y tree r = ∑ i, if x i = y i then 0 else coordinateCalls i tree r := by
  induction tree with
  | terminal a => simp [differingCalls, coordinateCalls]
  | query j next ih =>
    simp only [differingCalls, coordinateCalls]
    rw [ih r.1 r.2]
    have hsum : (∑ i, if x i = y i then 0 else
          ((if j = i then 1 else 0) + coordinateCalls i (next r.1) r.2)) =
        (∑ i, if x i = y i then 0 else (if j = i then 1 else 0)) +
        ∑ i, if x i = y i then 0 else coordinateCalls i (next r.1) r.2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> omega
    rw [hsum]
    congr 1
    have hpoint : ∀ i : ι, (if x i = y i then 0 else (if j = i then 1 else 0) : ℕ) =
        if i = j then (if x j = y j then 0 else 1) else 0 := by
      intro i
      by_cases h : i = j
      · subst i; simp
      · simp [h, Ne.symm h]
    simp_rw [hpoint]
    simp

/-- With earlier truths equal and later queries forbidden, the exponent is
exactly the sum of changed-coordinate calls in the current block. -/
theorem differingCalls_eq_sum_on [Fintype ι] (current : Finset ι) (x y : ι → Bool)
    {tree : QueryTree ι β} (h : Uses (fun i => i ∈ current ∨ x i = y i) tree) (r : tree.Record) :
    differingCalls x y tree r = ∑ i ∈ current, if x i = y i then 0 else coordinateCalls i tree r := by
  rw [differingCalls_eq_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ current)
  intro i hi hic
  by_cases heq : x i = y i
  · simp [heq]
  · have hu : Uses (fun j => j ≠ i) tree := h.mono (by
      intro j hj hji
      subst j
      exact hj.elim hic heq)
    simp [heq, coordinateCalls_zero_of_unused i hu r]

end QueryTree

section AgentTape
variable {ι β U : Type*} [Fintype U]

/-- The original agent tape is part of the retained response record. -/
abbrev AgentRecord (trees : U → QueryTree ι β) := (u : U) × (trees u).Record

def agentRecordMass (tapeMass : U → ℝ) (p : ι → ℝ) (world : ι → Bool)
    (trees : U → QueryTree ι β) (r : AgentRecord trees) : ℝ :=
  tapeMass r.1 * (trees r.1).recordMass p world r.2

def retainedMass (tapeMass : U → ℝ) (p : ι → ℝ) (world : ι → Bool)
    (trees : U → QueryTree ι β) (r : AgentRecord trees) : ℝ :=
  if (trees r.1).answer r.2 = none then 0 else agentRecordMass tapeMass p world trees r

theorem agentRecordMass_sum {tapeMass : U → ℝ} (ht : ∑ u, tapeMass u = 1)
    (p : ι → ℝ) (world : ι → Bool) (trees : U → QueryTree ι β) :
    ∑ r : AgentRecord trees, agentRecordMass tapeMass p world trees r = 1 := by
  simp only [agentRecordMass, Fintype.sum_sigma, ← Finset.mul_sum,
    QueryTree.recordMass_sum, mul_one, ht]

omit [Fintype U] in
theorem agentRecordMass_nonneg {tapeMass : U → ℝ} {p : ι → ℝ}
    (ht : ∀ u, 0 ≤ tapeMass u) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (trees : U → QueryTree ι β) (r : AgentRecord trees) :
    0 ≤ agentRecordMass tapeMass p world trees r :=
  mul_nonneg (ht _) (QueryTree.recordMass_nonneg hp hp' world _ _)

omit [Fintype U] in
theorem retainedMass_nonneg {tapeMass : U → ℝ} {p : ι → ℝ}
    (ht : ∀ u, 0 ≤ tapeMass u) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (trees : U → QueryTree ι β) (r : AgentRecord trees) :
    0 ≤ retainedMass tapeMass p world trees r := by
  unfold retainedMass
  split_ifs
  · exact le_rfl
  · exact agentRecordMass_nonneg ht hp hp' world trees r

omit [Fintype U] in
theorem retainedMass_le {tapeMass : U → ℝ} {p : ι → ℝ}
    (ht : ∀ u, 0 ≤ tapeMass u) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (trees : U → QueryTree ι β) (r : AgentRecord trees) :
    retainedMass tapeMass p world trees r ≤ agentRecordMass tapeMass p world trees r := by
  unfold retainedMass
  split_ifs
  · exact agentRecordMass_nonneg ht hp hp' world trees r
  · exact le_rfl

theorem retainedMass_sum_le {tapeMass : U → ℝ} {p : ι → ℝ}
    (ht : ∀ u, 0 ≤ tapeMass u) (hts : ∑ u, tapeMass u = 1) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (trees : U → QueryTree ι β) :
    ∑ r : AgentRecord trees, retainedMass tapeMass p world trees r ≤ 1 := by
  calc
    _ ≤ ∑ r, agentRecordMass tapeMass p world trees r :=
      Finset.sum_le_sum (fun r _ => retainedMass_le ht hp hp' world trees r)
    _ = 1 := agentRecordMass_sum hts p world trees

omit [Fintype U] in
/-- The original tape is integrated without conditioning on success. -/
theorem retainedMass_likelihood {tapeMass : U → ℝ} {p : ι → ℝ}
    (ht : ∀ u, 0 ≤ tapeMass u) (hp : ∀ i, 1 / 8 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (x y : ι → Bool) (trees : U → QueryTree ι β) (r : AgentRecord trees) :
    (1 / 7 : ℝ) ^ (trees r.1).differingCalls x y r.2 * retainedMass tapeMass p x trees r ≤
      retainedMass tapeMass p y trees r := by
  unfold retainedMass
  split_ifs
  · simp
  · have h := mul_le_mul_of_nonneg_left
        (QueryTree.recordMass_likelihood hp hp' x y (trees r.1) r.2) (ht r.1)
    simpa only [agentRecordMass, mul_assoc, mul_left_comm] using h

/-- Finite B.16 for every nonnegative selection density, including future
success selections that correlate with the full observed prefix. -/
theorem retained_sum_likelihood {tapeMass : U → ℝ} {p : ι → ℝ}
    (ht : ∀ u, 0 ≤ tapeMass u) (hp : ∀ i, 1 / 8 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (x y : ι → Bool) (trees : U → QueryTree ι β)
    (f : AgentRecord trees → ℝ) (hf : ∀ r, 0 ≤ f r) :
    (∑ r, f r * ((1 / 7 : ℝ) ^ (trees r.1).differingCalls x y r.2 * retainedMass tapeMass p x trees r)) ≤
      ∑ r, f r * retainedMass tapeMass p y trees r :=
  Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
    (retainedMass_likelihood ht hp hp' x y trees r) (hf r))

end AgentTape
end
end Transcript
end PaperMath
