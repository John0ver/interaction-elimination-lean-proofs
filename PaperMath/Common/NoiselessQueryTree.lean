module

public import PaperMath.Common.CertificateMinimum
public import Mathlib.Tactic

/-! Finite exact-coordinate decision trees. A random seed chooses a tree before
the unknown input is read. Each node observes one coordinate and branches on its
exact value. Query lists count actual repeated calls as well as distinct reads. -/

@[expose] public section
namespace PaperMath
namespace NoiselessVerification
noncomputable section
open scoped Classical

inductive QueryTree (ι : Type*) where
  | leaf (accept : Bool)
  | query (coordinate : ι) (next : ZMod 2 → QueryTree ι)

namespace QueryTree
variable {ι : Type*}

def run (t : QueryTree ι) (x : ι → ZMod 2) : Bool :=
  match t with
  | .leaf b => b
  | .query i next => run (next (x i)) x

def reads (t : QueryTree ι) (x : ι → ZMod 2) : List ι :=
  match t with
  | .leaf _ => []
  | .query i next => i :: reads (next (x i)) x

def calls (t : QueryTree ι) (x : ι → ZMod 2) : ℕ := (reads t x).length

/-- Exact indistinguishability along the actual candidate path of the tree. -/
theorem run_eq_of_agree_reads (t : QueryTree ι) (x z : ι → ZMod 2)
    (h : ∀ i ∈ reads t z, x i = z i) : run t x = run t z := by
  induction t with
  | leaf b => rfl
  | query i next ih =>
    have hi : x i = z i := h i (by simp [reads])
    simp only [run, hi]
    apply ih (z i)
    intro j hj
    exact h j (by simp [reads, hj])

/-- Different decisions require an actual query in the difference set. -/
theorem exists_differing_read (t : QueryTree ι) (x z : ι → ZMod 2)
    (h : run t x ≠ run t z) : ∃ i ∈ reads t z, z i ≠ x i := by
  by_contra! hn
  exact h (run_eq_of_agree_reads t x z (fun i hi => (hn i hi).symm))

end QueryTree

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

def acceptMass (p : Ω → ℝ) (t : Ω → QueryTree ι) (x : ι → ZMod 2) : ℝ :=
  ∑ ω, p ω * if (t ω).run x = true then 1 else 0

def queryProbability (p : Ω → ℝ) (t : Ω → QueryTree ι) (z : ι → ZMod 2) (i : ι) : ℝ :=
  ∑ ω, p ω * if i ∈ (t ω).reads z then 1 else 0

def expectedCalls (p : Ω → ℝ) (t : Ω → QueryTree ι) (z : ι → ZMod 2) : ℝ :=
  ∑ ω, p ω * ((t ω).calls z : ℝ)

omit [Fintype Ω] in
theorem acceptance_gap_le_difference_reads (t : QueryTree ι) (x z : ι → ZMod 2) :
    (if t.run z = true then (1 : ℝ) else 0) - (if t.run x = true then 1 else 0) ≤
      ∑ i ∈ differingCoordinates z x, if i ∈ t.reads z then 1 else 0 := by
  by_cases he : t.run x = t.run z
  · simp only [he, sub_self]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  · obtain ⟨i, hi, hd⟩ := t.exists_differing_read x z he
    have himem : i ∈ differingCoordinates z x := by simp [differingCoordinates, hd]
    have hsum : (1 : ℝ) ≤ ∑ i ∈ differingCoordinates z x,
        if i ∈ t.reads z then 1 else 0 := by
      have h := Finset.single_le_sum (s := differingCoordinates z x)
        (f := fun i => if i ∈ t.reads z then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) himem
      simpa only [hi, ite_true] using h
    have hb : (if t.run z = true then (1 : ℝ) else 0) -
        (if t.run x = true then 1 else 0) ≤ 1 := by split_ifs <;> norm_num
    exact hb.trans hsum

theorem acceptMass_gap_le_queryProbability (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (t : Ω → QueryTree ι) (x z : ι → ZMod 2) :
    acceptMass p t z - acceptMass p t x ≤
      ∑ i ∈ differingCoordinates z x, queryProbability p t z i := by
  have h := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (acceptance_gap_le_difference_reads (t ω) x z) (hp ω))
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  exact h

omit [Fintype ι] in
theorem queryProbability_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (t : Ω → QueryTree ι) (z : ι → ZMod 2) (i : ι) : 0 ≤ queryProbability p t z i :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (hp ω) (by split_ifs <;> norm_num))

theorem sum_queryProbability_le_calls (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (t : Ω → QueryTree ι) (z : ι → ZMod 2) :
    (∑ i, queryProbability p t z i) ≤ expectedCalls p t z := by
  unfold queryProbability expectedCalls
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left ?_ (hp ω)
  have hc : ((t ω).reads z).toFinset.card ≤ ((t ω).reads z).length := List.toFinset_card_le _
  have hid : (∑ i : ι, if i ∈ (t ω).reads z then (1 : ℝ) else 0) =
      (((t ω).reads z).toFinset.card : ℝ) := by
    have heq : Finset.univ.filter (fun i => i ∈ (t ω).reads z) = ((t ω).reads z).toFinset := by
      ext i
      simp
    simp only [Finset.sum_boole, heq]
  rw [hid]
  exact_mod_cast hc

/-- A genuine randomized exact-query strategy with acceptance gap 1/2
produces a feasible fractional certificate from twice its query probabilities. -/
theorem twice_queryProbability_certificate (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (t : Ω → QueryTree ι) (z : ι → ZMod 2) (D : Set (ι → ZMod 2))
    (hgap : ∀ x ∈ D, x ≠ z → 1 / 2 ≤ acceptMass p t z - acceptMass p t x) :
    IsCertificate z D (fun i => 2 * queryProbability p t z i) := by
  refine ⟨fun i => mul_nonneg (by norm_num) (queryProbability_nonneg p hp t z i), ?_⟩
  intro x hx hne
  have h := (hgap x hx hne).trans (acceptMass_gap_le_queryProbability p hp t x z)
  rw [← Finset.mul_sum]
  linarith

/-- The lower comparison is in expected actual calls on the supplied root,
and applies to adaptive trees with arbitrary finite private random seeds. -/
theorem tau_le_twice_expectedCalls (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (t : Ω → QueryTree ι) (z : ι → ZMod 2) (D : Set (ι → ZMod 2))
    (hgap : ∀ x ∈ D, x ≠ z → 1 / 2 ≤ acceptMass p t z - acceptMass p t x) :
    tau z D ≤ 2 * expectedCalls p t z := by
  have hc := tau_le_certificate (twice_queryProbability_certificate p hp t z D hgap)
  have hm := sum_queryProbability_le_calls p hp t z
  simp only [certificateMass, ← Finset.mul_sum] at hc
  linarith

/-- The source's sound one-sided verifier: accept the supplied root surely
and accept any distinct alternative with probability at most one half. -/
theorem sound_verifier_lower (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (_hs : ∑ ω, p ω = 1) (t : Ω → QueryTree ι) (z : ι → ZMod 2)
    (D : Set (ι → ZMod 2)) (hcomplete : acceptMass p t z = 1)
    (hsound : ∀ x ∈ D, x ≠ z → acceptMass p t x ≤ 1 / 2) :
    tau z D ≤ 2 * expectedCalls p t z := by
  apply tau_le_twice_expectedCalls p hp t z D
  intro x hx hne
  linarith [hsound x hx hne]

end
end NoiselessVerification
end PaperMath
