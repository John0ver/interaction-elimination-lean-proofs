module

public import PaperMath.Common.Certificates
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

/-! Finite probability rounding used in (C.2), final PDF physical p.36.
Only the distribution and its mathematical guarantees are formalized here. -/

@[expose] public section
namespace PaperMath
namespace CertificateSampling
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

def numerator (p : ι → ℝ) (Q : ℕ) (i₀ i : ι) : ℕ :=
  Nat.floor ((Q : ℝ) * p i) +
    if i = i₀ then Q - ∑ j, Nat.floor ((Q : ℝ) * p j) else 0

def distribution (p : ι → ℝ) (Q : ℕ) (i₀ i : ι) : ℝ :=
  (numerator p Q i₀ i : ℝ) / (Q : ℝ)

theorem sum_floor_le (p : ι → ℝ) (Q : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, Nat.floor ((Q : ℝ) * p i)) ≤ Q := by
  have h : (∑ i, (Nat.floor ((Q : ℝ) * p i) : ℝ)) ≤ (Q : ℝ) := by
    calc
      _ ≤ ∑ i, (Q : ℝ) * p i := Finset.sum_le_sum (fun i _ =>
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp i)))
      _ = _ := by rw [← Finset.mul_sum, hs, mul_one]
  exact_mod_cast h

theorem numerator_sum (p : ι → ℝ) (Q : ℕ) (i₀ : ι)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, numerator p Q i₀ i) = Q := by
  have h := sum_floor_le p Q hp hs
  simp only [numerator, Finset.sum_add_distrib]
  simpa using Nat.add_sub_of_le h

theorem distribution_nonneg (p : ι → ℝ) (Q : ℕ) (i₀ i : ι) :
    0 ≤ distribution p Q i₀ i := by
  unfold distribution
  positivity

theorem distribution_sum (p : ι → ℝ) (Q : ℕ) (i₀ : ι) (hQ : 0 < Q)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, distribution p Q i₀ i) = 1 := by
  simp only [distribution, ← Finset.sum_div, ← Nat.cast_sum,
    numerator_sum p Q i₀ hp hs]
  exact div_self (by exact_mod_cast hQ.ne')

theorem distribution_lower (p : ι → ℝ) (Q : ℕ) (i₀ i : ι) (hQ : 0 < Q) :
    p i - 1 / (Q : ℝ) ≤ distribution p Q i₀ i := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hnum : Nat.floor ((Q : ℝ) * p i) ≤ numerator p Q i₀ i := Nat.le_add_right _ _
  have hnumr : (Nat.floor ((Q : ℝ) * p i) : ℝ) ≤ (numerator p Q i₀ i : ℝ) := by
    exact_mod_cast hnum
  have hfloor := Nat.lt_floor_add_one ((Q : ℝ) * p i)
  unfold distribution
  apply (le_div_iff₀ hQr).mpr
  have hdiv : (1 / (Q : ℝ)) * (Q : ℝ) = 1 := by field_simp
  nlinarith

theorem subset_distribution_lower (p : ι → ℝ) (Q : ℕ) (i₀ : ι) (hQ : 0 < Q)
    (I : Finset ι) :
    (∑ i ∈ I, p i) - (Fintype.card ι : ℝ) / (Q : ℝ) ≤
      ∑ i ∈ I, distribution p Q i₀ i := by
  have hsum := Finset.sum_le_sum (s := I) (fun i _ => distribution_lower p Q i₀ i hQ)
  have hcard : (I.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Finset.card_le_univ I
  have hdiv := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div] at hsum
  linarith

/-- A capped feasible certificate gives the normalized weights used before rounding. -/
theorem normalized_weights {z : ι → ZMod 2} {C : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z C a) (ht : 0 < certificateMass a) :
    (∀ i, 0 ≤ a i / certificateMass a) ∧ (∑ i, a i / certificateMass a) = 1 := by
  refine ⟨fun i => div_nonneg (ha.1 i) ht.le, ?_⟩
  rw [← Finset.sum_div]
  exact div_self ht.ne'

/-- Equation (C.2): every set of certificate mass at least one receives
probability at least 1/(2t), for any rounding denominator at least 2r². -/
theorem certificate_subset_probability {z : ι → ZMod 2} {C : Set (ι → ZMod 2)}
    {a : ι → ℝ} (_ha : IsCertificate z C a) (hcap : ∀ i, a i ≤ 1)
    (ht : 0 < certificateMass a) (Q : ℕ) (i₀ : ι)
    (hQ : 2 * Fintype.card ι ^ 2 ≤ Q) (I : Finset ι)
    (hI : 1 ≤ ∑ i ∈ I, a i) :
    1 / (2 * certificateMass a) ≤
      ∑ i ∈ I, distribution (fun i => a i / certificateMass a) Q i₀ i := by
  let r : ℝ := Fintype.card ι
  let t : ℝ := certificateMass a
  have hrNat : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hr : 0 < r := by dsimp [r]; exact_mod_cast hrNat
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQreal : 2 * r ^ 2 ≤ (Q : ℝ) := by dsimp [r]; exact_mod_cast hQ
  have htr : t ≤ r := by
    calc
      _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hcap i)
      _ = _ := by simp [r]
  have hIt : 1 / t ≤ ∑ i ∈ I, a i / t := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hI ht.le
  have hround := subset_distribution_lower (fun i => a i / t) Q i₀ hQpos I
  change (∑ i ∈ I, a i / t) - r / (Q : ℝ) ≤ _ at hround
  have hsmall : r / (Q : ℝ) ≤ 1 / (2 * t) := by
    apply (div_le_div_iff₀ hQr (by dsimp [t]; positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left htr hr.le]
  have hid : 1 / t = 2 * (1 / (2 * t)) := by ring
  change 1 / (2 * t) ≤ _
  linarith

/-- The actual dyadic distribution in the proof of C.1. Its denominator is
the smallest power of two at least 2r²; every alternative is detected with
coordinate-selection probability at least 1/(2t), using its own constraint. -/
theorem exists_dyadic_certificate_distribution {z : ι → ZMod 2}
    {C : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z C a) (hcap : ∀ i, a i ≤ 1)
    (hne : ∃ y ∈ C, y ≠ z) :
    let Q := 2 ^ Nat.clog 2 (2 * Fintype.card ι ^ 2)
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      (∀ i, ∃ n : ℕ, q i = (n : ℝ) / (Q : ℝ)) ∧
      ∀ y ∈ C, y ≠ z →
        1 / (2 * certificateMass a) ≤ ∑ i ∈ differingCoordinates z y, q i := by
  obtain ⟨y, hy, hyz⟩ := hne
  have ht1 := ha.one_le_mass hy hyz
  have ht : 0 < certificateMass a := by linarith
  have htr : certificateMass a ≤ (Fintype.card ι : ℝ) := by
    calc
      _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hcap i)
      _ = _ := by simp
  have hr : 0 < Fintype.card ι := by
    exact_mod_cast (show (0 : ℝ) < Fintype.card ι by linarith)
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hr
  let Q := 2 ^ Nat.clog 2 (2 * Fintype.card ι ^ 2)
  have hQ : 2 * Fintype.card ι ^ 2 ≤ Q := Nat.le_pow_clog (by norm_num) _
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  let p := fun i => a i / certificateMass a
  obtain ⟨hp, hs⟩ := normalized_weights ha ht
  refine ⟨distribution p Q i₀, distribution_nonneg p Q i₀,
    distribution_sum p Q i₀ hQpos hp hs, ?_, ?_⟩
  · intro i
    refine ⟨numerator p Q i₀ i, ?_⟩
    simp only [distribution, Q, Nat.cast_pow, Nat.cast_ofNat]
  · intro w hw hwz
    exact certificate_subset_probability ha hcap ht Q i₀ hQ _ (ha.2 w hw hwz)

end
end CertificateSampling
end PaperMath
