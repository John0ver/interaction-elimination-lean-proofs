module

public import PaperMath.Common.FiniteProductLaw
public import PaperMath.Common.BSCNumerics

/-! Finite independent trials, with rejection at the first detected mismatch.
This module proves the mathematical combination steps of (C.9)--(C.11).
The one-bit BSC estimates are supplied by their separately proved stopping lemmas.
-/

@[expose] public section
namespace PaperMath
namespace CandidateTrials
noncomputable section
open scoped Classical
open FiniteProductLaw
variable {α : Type*} [Fintype α]

def acceptIndicator (reject : α → Bool) (x : α) : ℝ := if reject x then 0 else 1
def oppositeIndicator (opposite : α → Bool) (x : α) : ℝ := if opposite x then 1 else 0
def acceptMass (p : α → ℝ) (reject : α → Bool) : ℝ := ∑ x, p x * acceptIndicator reject x
def oppositeMass (p : α → ℝ) (opposite : α → Bool) : ℝ := ∑ x, p x * oppositeIndicator opposite x
def oppositeSurvivalMass (p : α → ℝ) (opposite reject : α → Bool) : ℝ :=
  ∑ x, p x * (oppositeIndicator opposite x * acceptIndicator reject x)

/-- This is one exactly when every fresh trial declares a match. -/
def acceptance (reject : α → Bool) {T : ℕ} (w : Fin T → α) : ℝ :=
  ∏ i, acceptIndicator reject (w i)

theorem acceptance_probability (p : α → ℝ) (reject : α → Bool) (T : ℕ) :
    expect p (acceptance (T := T) reject) = acceptMass p reject ^ T :=
  expect_product p (acceptIndicator reject) T

theorem acceptMass_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (reject : α → Bool) :
    0 ≤ acceptMass p reject := by
  apply Finset.sum_nonneg
  intro x hx
  exact mul_nonneg (hp x) (by cases h : reject x <;> simp [acceptIndicator, h])

theorem oppositeMass_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (opposite : α → Bool) :
    0 ≤ oppositeMass p opposite := by
  apply Finset.sum_nonneg
  intro x hx
  exact mul_nonneg (hp x) (by cases h : opposite x <;> simp [oppositeIndicator, h])

theorem acceptMass_le_one {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (reject : α → Bool) : acceptMass p reject ≤ 1 := by
  rw [← hs]
  apply Finset.sum_le_sum
  intro x hx
  cases h : reject x <;> simp [acceptIndicator, h, hp x]

/-- The true-root guarantee follows from actual fresh-trial multiplication. -/
theorem true_acceptance_ge {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (_hs : ∑ x, p x = 1) (reject : α → Bool) (T : ℕ) (hT : 1 ≤ T)
    (halarm : 1 - acceptMass p reject ≤ 1 / (10 * (T : ℝ))) :
    (9 / 10 : ℝ) ≤ expect p (acceptance (T := T) reject) := by
  rw [acceptance_probability]
  have hs0 := acceptMass_nonneg hp reject
  have hbern := one_add_mul_le_pow (a := acceptMass p reject - 1) (by linarith) T
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hmul := mul_le_mul_of_nonneg_left halarm hT0.le
  have hcancel : (T : ℝ) * (1 / (10 * (T : ℝ))) = 1 / 10 := by field_simp
  rw [hcancel] at hmul
  simp only [add_sub_cancel] at hbern
  nlinarith

/-- A fresh opposite trial is missed with mass at most one eighth of its selection mass. -/
theorem acceptMass_le_of_opposite_survival {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (opposite reject : α → Bool)
    (hmiss : oppositeSurvivalMass p opposite reject ≤ oppositeMass p opposite / 8) :
    acceptMass p reject ≤ 1 - (7 / 8 : ℝ) * oppositeMass p opposite := by
  have hpoint : ∀ x, p x * (acceptIndicator reject x + oppositeIndicator opposite x) ≤
      p x * (1 + oppositeIndicator opposite x * acceptIndicator reject x) := by
    intro x
    cases ho : opposite x <;> cases hr : reject x <;>
      simp [acceptIndicator, oppositeIndicator, ho, hr, hp x]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpoint x)
  simp only [mul_add, mul_one, Finset.sum_add_distrib, hs] at h
  change acceptMass p reject + oppositeMass p opposite ≤ 1 + oppositeSurvivalMass p opposite reject at h
  linarith

/-- Actual path cost: include the current test and stop after its first rejection. -/
def stoppedCost (reject : α → Bool) (cost : α → ℝ) : (T : ℕ) → (Fin T → α) → ℝ
  | 0, _ => 0
  | T + 1, w => cost (w 0) + if reject (w 0) then 0 else
      stoppedCost reject cost T (fun i => w i.succ)

theorem expect_stoppedCost_succ {p : α → ℝ} (hs : ∑ x, p x = 1)
    (reject : α → Bool) (cost : α → ℝ) (T : ℕ) :
    expect p (stoppedCost reject cost (T + 1)) =
      (∑ x, p x * cost x) + acceptMass p reject * expect p (stoppedCost reject cost T) := by
  rw [expect_succ]
  have hterm : ∀ x, expect p (fun w : Fin T → α => stoppedCost reject cost (T + 1) (Fin.cons x w)) =
      cost x + acceptIndicator reject x * expect p (stoppedCost reject cost T) := by
    intro x
    cases hx : reject x <;>
      simp only [stoppedCost, Fin.cons_zero, Fin.cons_succ, hx, Bool.false_eq_true,
        ite_false, ite_true, acceptIndicator, zero_mul, one_mul, add_zero,
        expect_add, expect_const hs]
  simp_rw [hterm]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, acceptMass]

omit [Fintype α] in
theorem stoppedCost_le_cap (reject : α → Bool) {cost : α → ℝ} {cap : ℝ}
    (hc : ∀ x, cost x ≤ cap) (hcap : 0 ≤ cap) (T : ℕ) (w : Fin T → α) :
    stoppedCost reject cost T w ≤ (T : ℝ) * cap := by
  induction T with
  | zero => simp [stoppedCost]
  | succ T ih =>
    simp only [stoppedCost, Nat.cast_add, Nat.cast_one]
    split_ifs
    · nlinarith [hc (w 0), Nat.cast_nonneg T (α := ℝ)]
    · have h := ih (fun i => w i.succ)
      nlinarith [hc (w 0)]

/-- The mean number of opposite tests actually reached is at most 8/7. -/
theorem expected_opposite_reached_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (opposite reject : α → Bool)
    (hmiss : oppositeSurvivalMass p opposite reject ≤ oppositeMass p opposite / 8) (T : ℕ) :
    expect p (stoppedCost reject (oppositeIndicator opposite) T) ≤ (8 : ℝ) / 7 := by
  have hs0 := acceptMass_nonneg hp reject
  have hsbound := acceptMass_le_of_opposite_survival hp hs opposite reject hmiss
  induction T with
  | zero => norm_num [stoppedCost, expect_const hs]
  | succ T ih =>
    rw [expect_stoppedCost_succ hs]
    change oppositeMass p opposite + acceptMass p reject *
      expect p (stoppedCost reject (oppositeIndicator opposite) T) ≤ (8 : ℝ) / 7
    nlinarith [mul_le_mul_of_nonneg_left ih hs0]

/-- The actual product acceptance probability obeys the C.10 bound. -/
theorem false_acceptance_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (opposite reject : α → Bool) {t H : ℝ} (ht : 1 ≤ t) (hH : 0 ≤ H)
    (hselect : 1 / (2 * t) ≤ oppositeMass p opposite)
    (hmiss : oppositeSurvivalMass p opposite reject ≤ oppositeMass p opposite / 8) :
    let T := Nat.ceil (4 * t * H)
    expect p (acceptance (T := T) reject) ≤ Real.exp (-H) := by
  dsimp only
  rw [acceptance_probability]
  have ht0 : 0 < t := by linarith
  have hs0 := acceptMass_nonneg hp reject
  have hsbound := acceptMass_le_of_opposite_survival hp hs opposite reject hmiss
  have hbase : acceptMass p reject ≤ 1 - 7 / (16 * t) := by
    have hprod := mul_le_mul_of_nonneg_left hselect (by norm_num : (0 : ℝ) ≤ 7 / 8)
    have heq : (7 / 8 : ℝ) * (1 / (2 * t)) = 7 / (16 * t) := by ring
    rw [heq] at hprod
    linarith
  have hbase0 : 0 ≤ 1 - 7 / (16 * t) := by
    have hfrac : 7 / (16 * t) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hexp := Real.add_one_le_exp (-(7 / (16 * t)))
  have hpow := pow_le_pow_left₀ hs0 (hbase.trans (by linarith : 1 - 7 / (16 * t) ≤
    Real.exp (-(7 / (16 * t))))) (Nat.ceil (4 * t * H))
  rw [← Real.exp_nat_mul] at hpow
  apply hpow.trans
  apply Real.exp_le_exp.mpr
  have hceil := Nat.le_ceil (4 * t * H)
  have hprod := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ 7 / (16 * t))
  have heq : (4 * t * H) * (7 / (16 * t)) = 7 * H / 4 := by field_simp; ring
  rw [heq] at hprod
  nlinarith

/-- The intermediate finite-product bound displayed in (C.10). -/
theorem false_acceptance_power_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (opposite reject : α → Bool) {t : ℝ}
    (hselect : 1 / (2 * t) ≤ oppositeMass p opposite)
    (hmiss : oppositeSurvivalMass p opposite reject ≤ oppositeMass p opposite / 8) (T : ℕ) :
    expect p (acceptance (T := T) reject) ≤ (1 - 7 / (16 * t)) ^ T := by
  rw [acceptance_probability]
  apply pow_le_pow_left₀ (acceptMass_nonneg hp reject)
  have h := acceptMass_le_of_opposite_survival hp hs opposite reject hmiss
  have hprod := mul_le_mul_of_nonneg_left hselect (by norm_num : (0 : ℝ) ≤ 7 / 8)
  have heq : (7 / 8 : ℝ) * (1 / (2 * t)) = 7 / (16 * t) := by ring
  rw [heq] at hprod
  linarith

omit [Fintype α] in
/-- The natural number of opposite-bit tests reached before the first rejection. -/
def stoppedCount (opposite reject : α → Bool) : (T : ℕ) → (Fin T → α) → ℕ
  | 0, _ => 0
  | T + 1, w => (if opposite (w 0) then 1 else 0) + if reject (w 0) then 0 else
      stoppedCount opposite reject T (fun i => w i.succ)

omit [Fintype α] in
theorem stoppedCount_cast (opposite reject : α → Bool) (T : ℕ) (w : Fin T → α) :
    (stoppedCount opposite reject T w : ℝ) = stoppedCost reject (oppositeIndicator opposite) T w := by
  induction T with
  | zero => simp [stoppedCount, stoppedCost]
  | succ T ih =>
    cases ho : opposite (w 0) <;> cases hr : reject (w 0) <;>
      simp [stoppedCount, stoppedCost, oppositeIndicator, ho, hr, ih]

/-- The actual opposite-count tail in (C.11), on the finite fresh-trial space. -/
theorem opposite_reached_tail {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (opposite reject : α → Bool)
    (hmiss : oppositeSurvivalMass p opposite reject ≤ oppositeMass p opposite / 8)
    (T k : ℕ) :
    expect p (fun w : Fin T → α => if k + 1 ≤ stoppedCount opposite reject T w then 1 else 0) ≤
      (1 / 8 : ℝ) ^ k := by
  have hmass : acceptMass p reject + 7 * oppositeSurvivalMass p opposite reject ≤ 1 := by
    have hb := acceptMass_le_of_opposite_survival hp hs opposite reject hmiss
    linarith
  induction T generalizing k with
  | zero =>
    simp only [stoppedCount, Nat.add_one_le_iff, Nat.not_lt_zero, ite_false]
    rw [expect_const hs]
    positivity
  | succ T ih =>
    cases k with
    | zero =>
      rw [pow_zero]
      calc
        _ ≤ expect p (fun _ : Fin (T + 1) → α => 1) := by
          apply expect_mono hp
          intro w
          split_ifs <;> norm_num
        _ = 1 := expect_const hs _ _
    | succ k =>
      rw [expect_succ]
      have hhead : ∀ x, expect p (fun w : Fin T → α =>
          if k + 1 + 1 ≤ stoppedCount opposite reject (T + 1) (Fin.cons x w) then 1 else 0) ≤
          (acceptIndicator reject x - oppositeIndicator opposite x * acceptIndicator reject x) *
            (1 / 8 : ℝ) ^ (k + 1) +
          (oppositeIndicator opposite x * acceptIndicator reject x) * (1 / 8 : ℝ) ^ k := by
        intro x
        cases ho : opposite x <;> cases hr : reject x
        · simpa [stoppedCount, oppositeIndicator, acceptIndicator, ho, hr] using ih (k + 1)
        · simp [stoppedCount, oppositeIndicator, acceptIndicator, ho, hr, expect_const hs]
        · have hcond : ∀ w : Fin T → α,
              (k + 1 + 1 ≤ 1 + stoppedCount opposite reject T w) ↔
                k + 1 ≤ stoppedCount opposite reject T w := by intro w; omega
          simpa only [stoppedCount, Fin.cons_zero, Fin.cons_succ, oppositeIndicator, acceptIndicator,
            ho, hr, Bool.false_eq_true, ite_false, ite_true, one_mul, sub_self, zero_mul,
            zero_add, hcond] using ih k
        · simp [stoppedCount, oppositeIndicator, acceptIndicator, ho, hr, expect_const hs]
      have hbound := Finset.sum_le_sum (s := Finset.univ)
        (fun x _ => mul_le_mul_of_nonneg_left (hhead x) (hp x))
      have hsum : (∑ x, p x *
          ((acceptIndicator reject x - oppositeIndicator opposite x * acceptIndicator reject x) *
              (1 / 8 : ℝ) ^ (k + 1) +
            (oppositeIndicator opposite x * acceptIndicator reject x) * (1 / 8 : ℝ) ^ k)) =
          (acceptMass p reject - oppositeSurvivalMass p opposite reject) * (1 / 8 : ℝ) ^ (k + 1) +
            oppositeSurvivalMass p opposite reject * (1 / 8 : ℝ) ^ k := by
        simp only [mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, acceptMass, oppositeSurvivalMass]
      rw [hsum] at hbound
      apply hbound.trans
      have hm := mul_le_mul_of_nonneg_right hmass (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) k)
      rw [pow_succ]
      nlinarith

/-- C.11's expectation comparison using actual per-trial mean costs. -/
theorem expected_total_cost_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (opposite reject : α → Bool) (cost : α → ℝ)
    (hmiss : oppositeSurvivalMass p opposite reject ≤ oppositeMass p opposite / 8)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcost : (∑ x, p x * cost x) ≤ a + b * oppositeMass p opposite) (T : ℕ) :
    expect p (stoppedCost reject cost T) ≤ a * T + b * (8 / 7 : ℝ) := by
  have hs0 := acceptMass_nonneg hp reject
  have ho0 := oppositeMass_nonneg hp opposite
  have hsbound := acceptMass_le_of_opposite_survival hp hs opposite reject hmiss
  have hs1 : acceptMass p reject ≤ 1 := by linarith
  have hstep : ∀ n, expect p (stoppedCost reject cost n) ≤ a * n +
      b * expect p (stoppedCost reject (oppositeIndicator opposite) n) := by
    intro n
    induction n with
    | zero => simp [stoppedCost, expect_const hs]
    | succ n ih =>
      rw [expect_stoppedCost_succ hs, expect_stoppedCost_succ hs]
      change _ ≤ a * ((n + 1 : ℕ) : ℝ) + b * (oppositeMass p opposite + _)
      have hmul := mul_le_mul_of_nonneg_left ih hs0
      have hamul := mul_le_mul_of_nonneg_right hs1 (mul_nonneg ha (Nat.cast_nonneg n))
      push_cast
      nlinarith
  have hcount := expected_opposite_reached_le hp hs opposite reject hmiss T
  have hbmul := mul_le_mul_of_nonneg_left hcount hb
  linarith [hstep T]

section Mixture
variable {ι β : Type*} [Fintype ι] [Fintype β]

/-- Actual coordinate selection followed by its own finite response experiment. -/
def mixtureWeight (q : ι → ℝ) (p : ι → β → ℝ) (x : ι × β) : ℝ := q x.1 * p x.1 x.2

omit [Fintype ι] [Fintype β] in
theorem mixtureWeight_nonneg {q : ι → ℝ} {p : ι → β → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i x, 0 ≤ p i x) : ∀ x, 0 ≤ mixtureWeight q p x :=
  fun x => mul_nonneg (hq x.1) (hp x.1 x.2)

theorem mixtureWeight_sum {q : ι → ℝ} {p : ι → β → ℝ}
    (hq : ∑ i, q i = 1) (hp : ∀ i, ∑ x, p i x = 1) : ∑ x, mixtureWeight q p x = 1 := by
  simp only [mixtureWeight, Fintype.sum_prod_type, ← Finset.mul_sum, hp, mul_one, hq]

theorem mixture_oppositeMass (q : ι → ℝ) (p : ι → β → ℝ)
    (hp : ∀ i, ∑ x, p i x = 1) (opposite : ι → Bool) :
    oppositeMass (mixtureWeight q p) (fun x => opposite x.1) = oppositeMass q opposite := by
  unfold oppositeMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  cases ho : opposite i <;> simp [mixtureWeight, oppositeIndicator, ho, ← Finset.mul_sum, hp]

theorem mixture_acceptMass (q : ι → ℝ) (p : ι → β → ℝ) (reject : ι × β → Bool) :
    acceptMass (mixtureWeight q p) reject = ∑ i, q i * acceptMass (p i) (fun x => reject (i, x)) := by
  simp only [acceptMass, mixtureWeight, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum,
    acceptIndicator]

/-- The opposite-bit miss bound is averaged over the actually sampled coordinates. -/
theorem mixture_opposite_survival_le {q : ι → ℝ} {p : ι → β → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, ∑ x, p i x = 1)
    (opposite : ι → Bool) (reject : ι × β → Bool)
    (hmiss : ∀ i, opposite i = true → acceptMass (p i) (fun x => reject (i, x)) ≤ 1 / 8) :
    oppositeSurvivalMass (mixtureWeight q p) (fun x => opposite x.1) reject ≤
      oppositeMass (mixtureWeight q p) (fun x => opposite x.1) / 8 := by
  rw [mixture_oppositeMass q p hp]
  unfold oppositeSurvivalMass
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, (q i * oppositeIndicator opposite i) / 8 := by
      apply Finset.sum_le_sum
      intro i hi
      cases ho : opposite i
      · simp [mixtureWeight, oppositeIndicator, ho]
      · have h := mul_le_mul_of_nonneg_left (hmiss i ho) (hq i)
        simpa only [mixtureWeight, oppositeIndicator, ho, ite_true, one_mul, mul_one,
          ← Finset.mul_sum, mul_assoc, acceptMass, acceptIndicator, mul_one_div] using h
    _ = _ := by rw [← Finset.sum_div]; rfl

/-- Uniform conditional mean bounds yield the one-trial mean-cost premise of C.11. -/
theorem mixture_mean_cost_le {q : ι → ℝ} {p : ι → β → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hqs : ∑ i, q i = 1) (hp : ∀ i, ∑ x, p i x = 1)
    (opposite : ι → Bool) (cost : ι × β → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hcost : ∀ i, (∑ x, p i x * cost (i, x)) ≤ if opposite i then b else a) :
    (∑ x, mixtureWeight q p x * cost x) ≤
      a + b * oppositeMass (mixtureWeight q p) (fun x => opposite x.1) := by
  rw [mixture_oppositeMass q p hp, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, q i * (a + b * oppositeIndicator opposite i) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [mixtureWeight, mul_assoc, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hq i)
      have h := hcost i
      cases ho : opposite i <;> simp only [oppositeIndicator, ho, ite_true, ite_false,
        Bool.false_eq_true, mul_zero, mul_one, add_zero] at h ⊢ <;> linarith
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hqs, one_mul, oppositeMass]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
end Mixture

end
end CandidateTrials
end PaperMath
