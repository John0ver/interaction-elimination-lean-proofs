module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic
public import PaperMath.Common.CertificateMinimum

@[expose] public section

namespace PaperMath

open scoped Classical
noncomputable section

variable {K ι : Type*} [Field K] [CharP K 2]

/-- Power syndromes of a binary support. In equation G.6 a nonzero binary
coefficient is one, so the sum is exactly over the support. -/
def supportPowerSum (a : ι → K) (s : Finset ι) (k : ℕ) : K :=
  ∑ i ∈ s, a i ^ k

/-- Equation G.6, indexed from zero: exponents 1, 3, ..., 2t-1. -/
def OddPowerChecks (a : ι → K) (s : Finset ι) (t : ℕ) : Prop :=
  ∀ l < t, supportPowerSum a s (2 * l + 1) = 0

theorem supportPowerSum_double (a : ι → K) (s : Finset ι) (k : ℕ) :
    supportPowerSum a s (2 * k) = (supportPowerSum a s k) ^ 2 := by
  unfold supportPowerSum
  rw [sum_pow_char 2]
  simp only [← pow_mul, Nat.mul_comm k 2]

/-- Repeated squaring supplies all even powers needed in the BCH argument. -/
theorem OddPowerChecks.all_powers {a : ι → K} {s : Finset ι} {t : ℕ}
    (h : OddPowerChecks a s t) (k : ℕ) (hk : 1 ≤ k) (hkt : k ≤ 2 * t) :
    supportPowerSum a s k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hodd : k % 2 = 1
    · have heq : k = 2 * (k / 2) + 1 := by omega
      rw [heq]
      exact h (k / 2) (by omega)
    · have heq : k = 2 * (k / 2) := by omega
      rw [heq, supportPowerSum_double, ih (k / 2) (by omega) (by omega) (by omega)]
      norm_num

omit [CharP K 2] in
/-- Distinct nonzero points cannot have their first n power sums all zero.
The Vandermonde equations use the point values themselves as coefficients. -/
theorem nonzero_points_power_sums {n : ℕ} (a : Fin n → K)
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0)
    (hs : ∀ k, 1 ≤ k → k ≤ n → ∑ i, a i ^ k = 0) : n = 0 := by
  have hv : a = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha
    intro j
    simpa only [← pow_succ'] using hs (j.val + 1) (by omega) (by omega)
  by_contra hn
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  exact hne i (congrFun hv i)

/-- The nonempty support of a word satisfying G.6 has at least 2t+1 positions.
No distance assumption is used: it follows from squaring and Vandermonde. -/
theorem OddPowerChecks.support_card_lower_bound {a : ι → K} {s : Finset ι} {t : ℕ}
    (h : OddPowerChecks a s t) (hinj : Set.InjOn a (s : Set ι))
    (hne : ∀ i ∈ s, a i ≠ 0) (hs : s.Nonempty) : 2 * t + 1 ≤ s.card := by
  by_contra hsmall
  have hcard : s.card ≤ 2 * t := by omega
  let e : Fin s.card ≃ s := s.equivFin.symm
  let b : Fin s.card → K := fun j => a (e j)
  have hb : Function.Injective b := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact hinj (e i).property (e j).property hij
  have hbne : ∀ j, b j ≠ 0 := fun j => hne (e j) (e j).property
  have hpow (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ s.card) : ∑ j, b j ^ k = 0 := by
    have heq : (∑ j, b j ^ k) = supportPowerSum a s k := by
      calc
        (∑ j, b j ^ k) = ∑ i : s, a i ^ k :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = supportPowerSum a s k := by
          change (∑ i ∈ s.attach, a i ^ k) = ∑ i ∈ s, a i ^ k
          exact Finset.sum_attach s (fun i => a i ^ k)
    rw [heq]
    exact h.all_powers k hk (hkn.trans hcard)
  have hz := nonzero_points_power_sums b hb hbne hpow
  exact hs.ne_empty (Finset.card_eq_zero.mp hz)

variable [Fintype ι]

def binarySupport (x : ι → ZMod 2) : Finset ι := Finset.univ.filter fun i => x i ≠ 0

/-- The field-valued odd power check in G.6. The binary scalar is represented
by its unique zero-or-one value in the field. -/
def binaryPowerCheck (a : ι → K) (x : ι → ZMod 2) (l : ℕ) : K :=
  ∑ i, (if x i = 0 then (0 : K) else 1) * a i ^ (2 * l + 1)

omit [CharP K 2] in
theorem binaryPowerCheck_eq_support (a : ι → K) (x : ι → ZMod 2) (l : ℕ) :
    binaryPowerCheck a x l = supportPowerSum a (binarySupport x) (2 * l + 1) := by
  simp only [binaryPowerCheck, supportPowerSum, binarySupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

/-- Kernel-distance assertion underlying G.6: all nonzero binary vectors with
zero odd power checks have Hamming weight at least 2t+1. -/
theorem binaryPowerChecks_min_weight (a : ι → K) (ha : Function.Injective a)
    (hane : ∀ i, a i ≠ 0) (t : ℕ) (x : ι → ZMod 2) (hx : x ≠ 0)
    (hchecks : ∀ l < t, binaryPowerCheck a x l = 0) :
    2 * t + 1 ≤ (binarySupport x).card := by
  have hs : (binarySupport x).Nonempty := by
    by_contra he
    apply hx
    ext i
    have hn : i ∉ binarySupport x := fun hi => he ⟨i, hi⟩
    simpa [binarySupport] using hn
  apply OddPowerChecks.support_card_lower_bound (s := binarySupport x)
    (a := a) (t := t) ?_ (fun _ _ _ _ h => ha h) (fun i _ => hane i) hs
  intro l hl
  rw [← binaryPowerCheck_eq_support]
  exact hchecks l hl

/-- The zero-syndrome binary code defined by the t checks in G.6. -/
def powerCheckCode (a : ι → K) (t : ℕ) : Set (ι → ZMod 2) :=
  {x | ∀ l < t, binaryPowerCheck a x l = 0}

omit [CharP K 2] in
theorem zero_mem_powerCheckCode (a : ι → K) (t : ℕ) : 0 ∈ powerCheckCode a t := by
  simp [powerCheckCode, binaryPowerCheck]

/-- The uniform weights used immediately after G.6 are feasible at root zero. -/
theorem powerCheckCode_uniform_certificate (a : ι → K) (ha : Function.Injective a)
    (hane : ∀ i, a i ≠ 0) (t : ℕ) :
    IsCertificate (0 : ι → ZMod 2) (powerCheckCode a t)
      (fun _ => (1 : ℝ) / (2 * t + 1 : ℕ)) := by
  constructor
  · intro i
    positivity
  · intro y hy hyne
    have hweight := binaryPowerChecks_min_weight a ha hane t y hyne hy
    have heq : differingCoordinates (0 : ι → ZMod 2) y = binarySupport y := by
      ext i
      simp [differingCoordinates, binarySupport, ne_comm]
    have hpos : (0 : ℝ) < (2 * t + 1 : ℕ) := by positivity
    have hreal : ((2 * t + 1 : ℕ) : ℝ) ≤ (binarySupport y).card := by
      exact_mod_cast hweight
    rw [heq]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one_div] using
      (le_div_iff₀ hpos).mpr (by simpa using hreal)

theorem tau_powerCheckCode_le (a : ι → K) (ha : Function.Injective a)
    (hane : ∀ i, a i ≠ 0) (t : ℕ) :
    tau 0 (powerCheckCode a t) ≤ (Fintype.card ι : ℝ) / (2 * t + 1 : ℕ) := by
  simpa [certificateMass, div_eq_mul_inv] using
    tau_le_certificate (powerCheckCode_uniform_certificate a ha hane t)

end
end PaperMath
