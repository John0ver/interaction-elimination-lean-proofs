module

public import PaperMath.Common.PowerChecks
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Reverse

/-! J.17–J.23. The key equations are indexed by the positive shift j = k - v.
The monic polynomial P has the reversed coefficients of the locator Λ.
Only syndromes numbered 1 through 2t occur. -/
@[expose] public section
namespace PaperMath.PowerLocator
noncomputable section
open Polynomial
open scoped Classical
variable {ι K : Type*} [Field K]

/-- Reversed form of J.19, using the monic term for the coefficient of Sₖ. -/
def Consistent (S : ℕ → K) (t : ℕ) (P : K[X]) : Prop :=
  P.Monic ∧ P.natDegree ≤ t ∧ ∀ j : ℕ, 1 ≤ j → j + P.natDegree ≤ 2*t →
    ∑ l ∈ Finset.range (P.natDegree + 1), P.coeff l * S (j + l) = 0

/-- All the data used by the key equations, with no assumption on S₀. -/
def Represents (S : ℕ → K) (t : ℕ) (a : ι → K) (s : Finset ι) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 2*t → S k = supportPowerSum a s k

variable {S : ℕ → K} {t : ℕ} {a : ι → K} {s : Finset ι} {P : K[X]}

theorem Represents.expand (hS : Represents S t a s) (P : K[X]) {j : ℕ}
    (hj : 1 ≤ j) (hjt : j + P.natDegree ≤ 2*t) :
    ∑ l ∈ Finset.range (P.natDegree + 1), P.coeff l * S (j + l) =
      ∑ i ∈ s, a i ^ j * P.eval (a i) := by
  calc
    _ = ∑ l ∈ Finset.range (P.natDegree + 1), ∑ i ∈ s, P.coeff l * (a i ^ (j + l)) := by
      apply Finset.sum_congr rfl
      intro l hl
      have h := Finset.mem_range.mp hl
      rw [hS (j+l) (by omega) (by omega), supportPowerSum, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [pow_add]
      ring

/-- The true support produces a solution even when the support is empty. -/
theorem Represents.consistent_nodal (hS : Represents S t a s) (hs : s.card ≤ t) :
    Consistent S t (Lagrange.nodal s a) := by
  refine ⟨Lagrange.nodal_monic, by simpa only [Lagrange.natDegree_nodal] using hs, ?_⟩
  intro j hj hjt
  rw [hS.expand _ hj hjt]
  exact Finset.sum_eq_zero (fun i hi => by rw [Lagrange.eval_nodal_at_node hi, mul_zero])

/-- J.22. A Vandermonde matrix with the nonzero node factors absorbed
into the unknowns forces every evaluation at a support point to vanish. -/
theorem Consistent.vanishes (hP : Consistent S t P) (hS : Represents S t a s)
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) (hs : s.card ≤ t) :
    ∀ i ∈ s, P.eval (a i) = 0 := by
  let e := s.equivFin.symm
  let b : Fin s.card → K := fun i => a (e i)
  let u : Fin s.card → K := fun i => b i * P.eval (b i)
  have hb : Function.Injective b := fun _ _ h => e.injective (Subtype.ext (ha h))
  have hu : u = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hb
    intro j
    have hdeg := hP.2.1
    have hj : j.val + 1 + P.natDegree ≤ 2*t := by omega
    have h := hP.2.2 (j.val+1) (by omega) hj
    rw [hS.expand P (by omega) hj] at h
    calc
      _ = ∑ i : s, a i ^ (j.val+1) * P.eval (a i) := by
        apply Fintype.sum_equiv e
        intro i
        dsimp [b, u]
        rw [pow_succ]
        ring
      _ = ∑ i ∈ s, a i ^ (j.val+1) * P.eval (a i) :=
        Finset.sum_attach s (fun i => a i ^ (j.val+1) * P.eval (a i))
      _ = 0 := h
  intro i hi
  have hz := congrFun hu (e.symm ⟨i,hi⟩)
  have hh : a i * P.eval (a i) = 0 := by simpa [u, b] using hz
  exact (mul_eq_zero.mp hh).resolve_left (hne i)

/-- There is no consistent smaller degree. -/
theorem Consistent.card_le (hP : Consistent S t P) (hS : Represents S t a s)
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) (hs : s.card ≤ t) :
    s.card ≤ P.natDegree := by
  by_contra! hlt
  apply hP.1.ne_zero
  apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s ha.injOn
  · rw [degree_eq_natDegree hP.1.ne_zero]
    exact_mod_cast hlt
  · exact hP.vanishes hS ha hne hs

/-- At the first consistent degree the monic solution is unique.
The Vandermonde argument and cancellation of the equal leading terms
also apply in characteristic two. -/
theorem Consistent.eq_nodal (hP : Consistent S t P) (hS : Represents S t a s)
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) (hs : s.card ≤ t)
    (hd : P.natDegree ≤ s.card) : P = Lagrange.nodal s a := by
  have he := le_antisymm hd (hP.card_le hS ha hne hs)
  apply Polynomial.eq_of_degree_le_of_eval_index_eq s ha.injOn
  · rw [degree_eq_natDegree hP.1.ne_zero, he]
  · rw [degree_eq_natDegree hP.1.ne_zero, he, Lagrange.degree_nodal]
  · exact hP.1.trans Lagrange.nodal_monic.symm
  · intro i hi
    rw [hP.vanishes hS ha hne hs i hi, Lagrange.eval_nodal_at_node hi]

/-- Inverse-root form of the scan in J.20. -/
theorem inverse_root (P : K[X]) (x : K) (hx : x ≠ 0) :
    P.reverse.eval x⁻¹ = 0 ↔ P.eval x = 0 := by
  let _ : Invertible x := invertibleOfNonzero hx
  simpa only [invOf_eq_inv, Polynomial.eval₂_at_apply, Polynomial.eval₂_id] using
    Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id K) x P

theorem nodal_scan [Fintype ι] (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0)
    (s : Finset ι) :
    Finset.univ.filter (fun i => (Lagrange.nodal s a).reverse.eval (a i)⁻¹ = 0) = s := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, inverse_root _ _ (hne i)]
  constructor
  · intro hx
    by_contra hi
    apply Lagrange.eval_nodal_not_at_node (v := a) (s := s) (x := a i) _ hx
    intro k hk h
    exact hi ((ha h).symm ▸ hk)
  · exact Lagrange.eval_nodal_at_node

/-- Exactly the product in J.21. -/
theorem locator_product [CharP K 2] (s : Finset ι) (a : ι → K) :
    (Lagrange.nodal s a).reverse = ∏ i ∈ s, (1 + C (a i) * X) := by
  rw [Lagrange.nodal_eq]
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.reverse, Polynomial.reflect_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, reverse_mul_of_domain, ih]
    have h : (X - C (a i)).reverse = 1 + C (a i) * X := by
      rw [Polynomial.reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one,
        sub_eq_add_neg, ← neg_mul, ← map_neg, CharTwo.neg_eq]
    rw [h]

/-- In J.23 the column index below is ν−ℓ. Thus no permutation is needed.
This is the product of the positive-power matrix and the ordinary Vandermonde. -/
def momentMatrix {n : ℕ} (b : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun j l => ∑ i, b i ^ (j.val + 1 + l.val)

theorem momentMatrix_expansion {n : ℕ} (b : Fin n → K) (u : Fin n → K) (j : Fin n) :
    (momentMatrix b).mulVec u j =
      ∑ i, (b i * (∑ l, u l * b i ^ l.val)) * b i ^ j.val := by
  change (∑ l, (∑ i, b i ^ (j.val+1+l.val)) * u l) = _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [pow_add, pow_succ]
  ring

/-- Both Vandermonde factors in J.23 have trivial kernel, including in
characteristic two. Thus the system determines all ν coefficients. -/
theorem momentMatrix_injective {n : ℕ} (b : Fin n → K)
    (hb : Function.Injective b) (hne : ∀ i, b i ≠ 0) :
    Function.Injective (momentMatrix b).mulVec := by
  have htriv : ∀ u : Fin n → K, (momentMatrix b).mulVec u = 0 → u = 0 := by
    intro u hu
    have hz : (fun i => b i * (∑ l, u l * b i ^ l.val)) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hb
      intro j
      rw [← momentMatrix_expansion, hu]
      rfl
    have hs : ∀ i, ∑ l, u l * b i ^ l.val = 0 := fun i =>
      (mul_eq_zero.mp (congrFun hz i)).resolve_left (hne i)
    let V := Matrix.vandermonde b
    have hv : V.mulVec u = 0 := by
      funext i
      simpa [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using hs i
    have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hb
    exact (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hdet))) (hv.trans (by simp))
  intro x y h
  exact sub_eq_zero.mp (htriv (x-y) (by rw [Matrix.mulVec_sub, h, sub_self]))

/-- Minimal consistency does not refer to a hidden support. -/
def FirstSolution (S : ℕ → K) (t : ℕ) (P : K[X]) : Prop :=
  Consistent S t P ∧ ∀ Q, Consistent S t Q → P.natDegree ≤ Q.natDegree

theorem firstSolution_iff (hS : Represents S t a s)
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) (hs : s.card ≤ t) :
    FirstSolution S t P ↔ P = Lagrange.nodal s a := by
  constructor
  · rintro ⟨hp, hmin⟩
    apply hp.eq_nodal hS ha hne hs
    simpa only [Lagrange.natDegree_nodal] using hmin _ (hS.consistent_nodal hs)
  · rintro rfl
    refine ⟨hS.consistent_nodal hs, ?_⟩
    intro Q hQ
    rw [Lagrange.natDegree_nodal]
    exact hQ.card_le hS ha hne hs

theorem exists_firstSolution (h : ∃ P, Consistent S t P) :
    ∃ P, FirstSolution S t P := by
  have hdeg : ∃ n : ℕ, ∃ P, Consistent S t P ∧ P.natDegree = n := by
    obtain ⟨P, hp⟩ := h
    exact ⟨_, P, hp, rfl⟩
  obtain ⟨P, hp, hP⟩ := Nat.find_spec hdeg
  exact ⟨P, hp, fun Q hQ => hP.le.trans (Nat.find_min' hdeg ⟨Q, hQ, rfl⟩)⟩

/-- The odd syndromes specify all positive syndromes up to 2t by squaring. -/
theorem represents_of_odd [CharP K 2]
    (ho : ∀ l < t, S (2*l+1) = supportPowerSum a s (2*l+1))
    (he : ∀ k, 1 ≤ k → 2*k ≤ 2*t → S (2*k) = S k ^ 2) :
    Represents S t a s := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hkt
    by_cases hodd : k % 2 = 1
    · exact (show k = 2*(k/2)+1 by omega) ▸ ho (k/2) (by omega)
    · have h : k = 2*(k/2) := by omega
      conv_lhs => rw [h]
      rw [he _ (by omega) (by omega), ih (k/2) (by omega) (by omega) (by omega),
        ← supportPowerSum_double, ← h]

end
end PaperMath.PowerLocator
