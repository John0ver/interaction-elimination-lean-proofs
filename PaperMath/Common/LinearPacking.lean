module

public import PaperMath.Common.CertificateCounting
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Weighted packing for a binary linear code

Source: final PDF, physical page 56, Lemma G.1 and equation (G.2).
The same weight vector is used at every codeword, as required by the paper.
-/

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

def weightedDistance (a : ι → ℝ) (x y : ι → ZMod 2) : ℝ :=
  ∑ i ∈ differingCoordinates x y, a i

theorem weightedDistance_comm (a : ι → ℝ) (x y : ι → ZMod 2) :
    weightedDistance a x y = weightedDistance a y x := by
  simp only [weightedDistance, differingCoordinates, ne_comm]

theorem weightedDistance_translate (a : ι → ℝ) (x y v : ι → ZMod 2) :
    weightedDistance a (x + v) (y + v) = weightedDistance a x y := by
  rw [weightedDistance, differingCoordinates_add]
  rfl

theorem weightedDistance_triangle (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x y z : ι → ZMod 2) :
    weightedDistance a x z ≤ weightedDistance a x y + weightedDistance a y z := by
  simp only [weightedDistance, differingCoordinates, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hxy : x i = y i
  · simp [hxy]
  · by_cases hyz : y i = z i
    · simp [hyz]
    · by_cases hxz : x i = z i
      · have hzy : z i ≠ y i := fun h => hyz h.symm
        simpa [hxy, hyz, hxz, hzy] using add_nonneg (ha i) (ha i)
      · simpa [hxy, hyz, hxz] using
          (show a i ≤ a i + a i from le_add_of_nonneg_right (ha i))

/-- A common feasible root-zero certificate separates every distinct codeword pair. -/
theorem codeword_weightedDistance_ge_one (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a)
    {x y : ι → ZMod 2} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :
    1 ≤ weightedDistance a x y := by
  have hdiff : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have h := ha.2 (y - x) (D.sub_mem hy hx) hdiff
  change 1 ≤ weightedDistance a 0 (y - x) at h
  have ht := weightedDistance_translate a 0 (y - x) x
  simp only [zero_add, sub_add_cancel] at ht
  rw [ht]
  exact h

def weightedSmallBall (a : ι → ℝ) : Finset (ι → ZMod 2) :=
  Finset.univ.filter fun z => weightedDistance a 0 z ≤ 1 / 3

/-- Balls of radius 1/3 around distinct codewords are disjoint, even with zero weights. -/
theorem weightedBall_add_injective (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a) :
    Function.Injective (fun p : D × weightedSmallBall a => (p.1 : ι → ZMod 2) + p.2.val) := by
  intro p q heq
  change (p.1 : ι → ZMod 2) + p.2.val = (q.1 : ι → ZMod 2) + q.2.val at heq
  have hdpq : (p.1 : ι → ZMod 2) = q.1 := by
    by_contra hne
    have hsep := codeword_weightedDistance_ge_one D ha p.1.property q.1.property hne
    have htri := weightedDistance_triangle a ha.1 p.1
      ((p.1 : ι → ZMod 2) + p.2.val) q.1
    have hp := (Finset.mem_filter.mp p.2.property).2
    have hq := (Finset.mem_filter.mp q.2.property).2
    have hpdist : weightedDistance a p.1 ((p.1 : ι → ZMod 2) + p.2.val) =
        weightedDistance a 0 p.2.val := by
      simpa only [zero_add, add_zero, add_comm] using weightedDistance_translate a 0 p.2.val p.1
    have hqdist : weightedDistance a ((p.1 : ι → ZMod 2) + p.2.val) q.1 =
        weightedDistance a 0 q.2.val := by
      rw [heq, weightedDistance_comm]
      simpa only [zero_add, add_zero, add_comm] using weightedDistance_translate a 0 q.2.val q.1
    rw [hpdist, hqdist] at htri
    linarith
  apply Prod.ext
  · exact Subtype.ext hdpq
  · apply Subtype.ext
    rw [hdpq] at heq
    exact add_left_cancel heq

/-- The packing injection bounds the product of code and ball cardinalities. -/
theorem weightedBall_card_mul_code_card_le (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a) :
    (D : Set (ι → ZMod 2)).toFinset.card * (weightedSmallBall a).card ≤ 2 ^ Fintype.card ι := by
  have h := Fintype.card_le_of_injective _ (weightedBall_add_injective D ha)
  simpa [Set.toFinset_card, Fintype.card_prod, ZMod.card] using h

/-- Equation (G.2): the small weighted ball has at most 2^codimension elements. -/
theorem weightedBall_card_le_pow_codimension (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a) :
    (weightedSmallBall a).card ≤ 2 ^ (Fintype.card ι - Module.finrank (ZMod 2) D) := by
  have h := weightedBall_card_mul_code_card_le D ha
  rw [card_binarySubspace] at h
  have hdim : Module.finrank (ZMod 2) D ≤ Fintype.card ι := by
    have hd := D.finrank_le
    simp at hd
    convert hd using 1
  have hr : Fintype.card ι = Module.finrank (ZMod 2) D +
      (Fintype.card ι - Module.finrank (ZMod 2) D) := (Nat.add_sub_of_le hdim).symm
  rw [hr, pow_add] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

/-- The binary word with support exactly I. -/
def supportWord (I : Finset ι) : ι → ZMod 2 := fun i => if i ∈ I then 1 else 0

omit [Fintype ι] in
theorem supportWord_injective : Function.Injective (supportWord (ι := ι)) := by
  intro I J h
  ext i
  have hi := congrFun h i
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;>
    simp_all [supportWord]

theorem weightedDistance_supportWord (a : ι → ℝ) (I : Finset ι) :
    weightedDistance a 0 (supportWord I) = ∑ i ∈ I, a i := by
  simp [weightedDistance, differingCoordinates, supportWord]

/-- At least half the t-subsets have weight at most 1/3 when their mean is at most 1/6. -/
theorem half_subsets_have_small_weight (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (t : ℕ) (ht : 1 ≤ t) (htr : t ≤ Fintype.card ι)
    (hsmall : 6 * (t : ℝ) * certificateMass a ≤ (Fintype.card ι : ℝ)) :
    (Fintype.card ι).choose t ≤
      2 * (((Finset.univ : Finset ι).powersetCard t).filter
        (fun I => (∑ i ∈ I, a i) ≤ 1 / 3)).card := by
  let S := (Finset.univ : Finset ι).powersetCard t
  let good := S.filter (fun I => (∑ i ∈ I, a i) ≤ 1 / 3)
  have hr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ht.trans htr))
  have hsum : (∑ I ∈ S, ∑ i ∈ I, a i) ≤ (S.card : ℝ) / 6 := by
    rw [show S = (Finset.univ : Finset ι).powersetCard t from rfl,
      sum_powersetCard_coordinate_mass t ht]
    have hrelN := Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (t - 1)
    simp only [Nat.sub_add_cancel (ht.trans htr), Nat.sub_add_cancel ht] at hrelN
    have hrel : (Fintype.card ι : ℝ) * ((Fintype.card ι - 1).choose (t - 1) : ℝ) =
        (S.card : ℝ) * (t : ℝ) := by
      simpa [S, Finset.card_powersetCard] using (show
        (Fintype.card ι : ℝ) * ((Fintype.card ι - 1).choose (t - 1) : ℝ) =
        ((Fintype.card ι).choose t : ℝ) * (t : ℝ) by exact_mod_cast hrelN)
    have hrelM := congrArg (fun q : ℝ => q * certificateMass a) hrel
    have hbound := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg S.card)
    change ((Fintype.card ι - 1).choose (t - 1) : ℝ) * certificateMass a ≤ _
    nlinarith
  have hpoint (I : Finset ι) (hI : I ∈ S) :
      (1 : ℝ) / 3 ≤ (∑ i ∈ I, a i) + if I ∈ good then 1 / 3 else 0 := by
    by_cases hg : I ∈ good
    · simp only [hg, ite_true]
      linarith [Finset.sum_nonneg (fun i (_ : i ∈ I) => ha i)]
    · have hw : 1 / 3 < ∑ i ∈ I, a i := by
        apply lt_of_not_ge
        intro hle
        exact hg (Finset.mem_filter.mpr ⟨hI, hle⟩)
      simp only [hg, ite_false, add_zero]
      exact hw.le
  have h := Finset.sum_le_sum (fun I hI => hpoint I hI)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at h
  have heq : S.filter (fun I => I ∈ good) = good := by
    ext I
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => (Finset.mem_filter.mp h).1)
  rw [heq] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hreal : (S.card : ℝ) ≤ 2 * (good.card : ℝ) := by linarith
  have hnat : S.card ≤ 2 * good.card := by exact_mod_cast hreal
  simpa [S, good, Finset.card_powersetCard] using hnat

/-- The binomial coefficient bound obtained by combining averaging with (G.2). -/
theorem choose_le_pow_codimension_add_one (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a)
    (t : ℕ) (ht : 1 ≤ t) (htr : t ≤ Fintype.card ι)
    (hsmall : 6 * (t : ℝ) * certificateMass a ≤ (Fintype.card ι : ℝ)) :
    (Fintype.card ι).choose t ≤ 2 ^ (Fintype.card ι - Module.finrank (ZMod 2) D + 1) := by
  let good := ((Finset.univ : Finset ι).powersetCard t).filter
    (fun I => (∑ i ∈ I, a i) ≤ 1 / 3)
  have hmap : ∀ I ∈ good, supportWord I ∈ weightedSmallBall a := by
    intro I hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [weightedDistance_supportWord]
      exact (Finset.mem_filter.mp hI).2⟩
  let embed : good → weightedSmallBall a := fun I => ⟨supportWord I.val, hmap I.val I.property⟩
  have hinj : Function.Injective embed := by
    intro I J heq
    apply Subtype.ext
    apply supportWord_injective
    exact congrArg Subtype.val heq
  have hcard : good.card ≤ (weightedSmallBall a).card := by
    simpa using Fintype.card_le_of_injective embed hinj
  calc
    _ ≤ 2 * good.card := half_subsets_have_small_weight a ha.1 t ht htr hsmall
    _ ≤ 2 * 2 ^ (Fintype.card ι - Module.finrank (ZMod 2) D) :=
      Nat.mul_le_mul_left 2 (hcard.trans (weightedBall_card_le_pow_codimension D ha))
    _ = _ := by rw [pow_succ]; omega

/-- The elementary binomial lower bound used in (G.4), including t=0. -/
theorem pow_div_le_choose (r t : ℕ) (htr : t ≤ r) :
    ((r : ℝ) / (t : ℝ)) ^ t ≤ (r.choose t : ℝ) := by
  induction t generalizing r with
  | zero => simp
  | succ t ih =>
    by_cases ht : t = 0
    · subst t
      simp
    have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
    have htp : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hr1 : 1 ≤ r := by omega
    have htrR : (t : ℝ) + 1 ≤ r := by exact_mod_cast htr
    have hprev := ih (r - 1) (by omega)
    have hratio : (r : ℝ) / ((t : ℝ) + 1) ≤ ((r - 1 : ℕ) : ℝ) / (t : ℝ) := by
      apply (div_le_div_iff₀ htp htpos).mpr
      rw [Nat.cast_sub hr1]
      norm_num only [Nat.cast_one]
      nlinarith
    have hpow := (pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ) / ((t : ℝ) + 1)) hratio t).trans hprev
    have hrelN := Nat.add_one_mul_choose_eq (r - 1) t
    rw [Nat.sub_add_cancel hr1] at hrelN
    have hrel : (r : ℝ) * ((r - 1).choose t : ℝ) =
        (r.choose (t + 1) : ℝ) * ((t : ℝ) + 1) := by exact_mod_cast hrelN
    simp only [Nat.cast_add, Nat.cast_one]
    calc
      _ = (r : ℝ) / ((t : ℝ) + 1) * ((r : ℝ) / ((t : ℝ) + 1)) ^ t := by
        rw [pow_succ]
        ring
      _ ≤ (r : ℝ) / ((t : ℝ) + 1) * ((r - 1).choose t : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by
        rw [div_mul_eq_mul_div, hrel, mul_div_cancel_right₀ _ htp.ne']

/-- Equation (G.4), under the radius condition used by the packing argument. -/
theorem packing_log_bound (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a)
    (t : ℕ) (ht : 1 ≤ t) (htr : t ≤ Fintype.card ι)
    (hsmall : 6 * (t : ℝ) * certificateMass a ≤ (Fintype.card ι : ℝ)) :
    (t : ℝ) * Real.logb 2 ((Fintype.card ι : ℝ) / (t : ℝ)) ≤
      (Fintype.card ι - Module.finrank (ZMod 2) D : ℕ) + (1 : ℝ) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  have hrpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ht.trans htr))
  have hlow := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < ((Fintype.card ι : ℝ) / (t : ℝ)) ^ t)
    (pow_div_le_choose (Fintype.card ι) t htr)
  have hcard : (0 : ℝ) < ((Fintype.card ι).choose t : ℝ) := by exact_mod_cast Nat.choose_pos htr
  have hupp := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard
    (show ((Fintype.card ι).choose t : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card ι - Module.finrank (ZMod 2) D + 1) by
      exact_mod_cast choose_le_pow_codimension_add_one D ha t ht htr hsmall)
  have h := hlow.trans hupp
  simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Nat.cast_add, Nat.cast_one] using h

/-- The integer radius parameter in (G.3), together with all bounds needed in (G.4)-(G.5). -/
theorem exists_packing_size (r : ℕ) (M : ℝ) (hr : 24 ≤ r) (hM : 0 ≤ M)
    (hsmall : M < (r : ℝ) / 24) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ r ∧ 6 * (t : ℝ) * M ≤ (r : ℝ) ∧
      (r : ℝ) / (24 * (M + 1)) ≤ (t : ℝ) ∧
      12 * (M + 1) ≤ (r : ℝ) / (t : ℝ) := by
  let u := (r : ℝ) / (12 * (M + 1))
  let t := ⌊u⌋₊
  have hrR : (24 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < 12 * (M + 1) := by positivity
  have hu : 1 < u := by
    apply (lt_div_iff₀ hd).mpr
    nlinarith
  have hu0 : 0 ≤ u := by linarith
  have ht : 1 ≤ t := (Nat.le_floor_iff hu0).mpr (by simpa using hu.le)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htu : (t : ℝ) ≤ u := Nat.floor_le hu0
  have hut : u < (t : ℝ) + 1 := Nat.lt_floor_add_one u
  have hprod : (t : ℝ) * (12 * (M + 1)) ≤ r := (le_div_iff₀ hd).mp htu
  have htrR : (t : ℝ) ≤ r := by nlinarith
  have htr : t ≤ r := by exact_mod_cast htrR
  have htm : 6 * (t : ℝ) * M ≤ (r : ℝ) := by nlinarith
  have hu2 : u ≤ 2 * (t : ℝ) := by linarith
  have hprod2 : (r : ℝ) ≤ (2 * (t : ℝ)) * (12 * (M + 1)) := (div_le_iff₀ hd).mp hu2
  have htlower : (r : ℝ) / (24 * (M + 1)) ≤ (t : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 24 * (M + 1))).mpr
    nlinarith
  have hratio : 12 * (M + 1) ≤ (r : ℝ) / (t : ℝ) := by
    apply (le_div_iff₀ (by linarith : (0 : ℝ) < t)).mpr
    nlinarith
  exact ⟨t, ht, htr, htm, htlower, hratio⟩

/-- The stronger logarithmic tradeoff in the first inequality of (G.5). -/
theorem packing_log_tradeoff (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a)
    (hr : 24 ≤ Fintype.card ι) (hsmall : certificateMass a < (Fintype.card ι : ℝ) / 24) :
    (Fintype.card ι : ℝ) / (24 * (certificateMass a + 1)) *
        Real.logb 2 (12 * (certificateMass a + 1)) ≤
      (Fintype.card ι - Module.finrank (ZMod 2) D : ℕ) + (1 : ℝ) := by
  have hM := ha.mass_nonneg
  obtain ⟨t, ht, htr, htm, htlower, hratio⟩ :=
    exists_packing_size (Fintype.card ι) (certificateMass a) hr hM hsmall
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < 12 * (certificateMass a + 1)) hratio
  have hlog0 : 0 ≤ Real.logb 2 (12 * (certificateMass a + 1)) := by
    exact Real.logb_nonneg (by norm_num) (by linarith)
  exact (mul_le_mul_of_nonneg_right htlower hlog0).trans
    ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t)).trans (packing_log_bound D ha t ht htr htm))

/-- Equation (G.5) in the form consumed by the final numerical lower-bound argument. -/
theorem packing_entropy_tradeoff (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a)
    (hr : 24 ≤ Fintype.card ι) (hsmall : certificateMass a < (Fintype.card ι : ℝ) / 24) :
    (Fintype.card ι : ℝ) / (24 * (certificateMass a + 1)) *
        Real.logb 2 (certificateMass a + 2) ≤
      (Fintype.card ι - Module.finrank (ZMod 2) D : ℕ) + (1 : ℝ) := by
  have hM := ha.mass_nonneg
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < certificateMass a + 2)
    (by linarith : certificateMass a + 2 ≤ 12 * (certificateMass a + 1))
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (packing_log_tradeoff D ha hr hsmall)

end
end PaperMath
