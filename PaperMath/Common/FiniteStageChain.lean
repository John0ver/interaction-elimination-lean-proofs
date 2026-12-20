module

public import PaperMath.Common.FiniteProductLaw

/-! Fresh finite stage experiments, stopped by the external first-error feedback.
The sample type may differ between stages. These are mathematical probability
and paid-call identities, not assumptions about a source theorem. -/
@[expose] public section
namespace PaperMath
namespace FiniteStageChain
noncomputable section
open scoped Classical
variable {m : ℕ} {α : Fin m → Type*} [∀ j, Fintype (α j)]

def weight (p : ∀ j, α j → ℝ) (w : ∀ j, α j) : ℝ := ∏ j, p j (w j)
def expect (p : ∀ j, α j → ℝ) (f : (∀ j, α j) → ℝ) : ℝ := ∑ w, weight p w * f w

omit [∀ j, Fintype (α j)] in
theorem weight_nonneg {p : ∀ j, α j → ℝ} (hp : ∀ j x, 0 ≤ p j x) (w : ∀ j, α j) :
    0 ≤ weight p w := Finset.prod_nonneg (fun j _ => hp j (w j))

theorem weight_sum {p : ∀ j, α j → ℝ} (hs : ∀ j, ∑ x, p j x = 1) :
    ∑ w, weight p w = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [hs]

theorem expect_mono {p : ∀ j, α j → ℝ} (hp : ∀ j x, 0 ≤ p j x)
    {f g : (∀ j, α j) → ℝ} (hfg : ∀ w, f w ≤ g w) : expect p f ≤ expect p g :=
  Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hfg w) (weight_nonneg hp w))

theorem expect_sum {κ : Type*} [Fintype κ] (p : ∀ j, α j → ℝ)
    (f : κ → (∀ j, α j) → ℝ) : expect p (fun w => ∑ k, f k w) = ∑ k, expect p (f k) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- True marginal law, including the dependent sample-type transport. -/
theorem expect_coordinate (p : ∀ j, α j → ℝ) (hs : ∀ j, ∑ x, p j x = 1)
    (i : Fin m) (f : α i → ℝ) : expect p (fun w => f (w i)) = ∑ x, p i x * f x := by
  let g : ∀ j, α j → ℝ := fun j x => p j x * if h : j = i then f (h ▸ x) else 1
  have hpoint (w : ∀ j, α j) : weight p w * f (w i) = ∏ j, g j (w j) := by
    dsimp [g]
    rw [Finset.prod_mul_distrib]
    simp [weight]
  unfold expect
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  have hsum (j : Fin m) : (∑ x, g j x) = if j = i then (∑ x, p i x * f x) else 1 := by
    by_cases hj : j = i
    · subst j; simp [g]
    · simp [g, hj, hs]
  simp_rw [hsum]
  simp

def reached (good : ∀ j, α j → Bool) (w : ∀ j, α j) (j : Fin m) : Prop :=
  ∀ i, i < j → good i (w i) = true

def failed (good : ∀ j, α j → Bool) (w : ∀ j, α j) : Prop :=
  ∃ j, good j (w j) = false

/-- Later tapes are a coupling device: actual paid calls stop at the first
failed external submission, while all calls inside the failed stage are charged. -/
def stoppedCalls (good : ∀ j, α j → Bool) (calls : ∀ j, α j → ℕ) (w : ∀ j, α j) : ℕ :=
  ∑ j, if reached good w j then calls j (w j) else 0

omit [∀ j, Fintype (α j)] in
theorem failed_iff_first_failure (good : ∀ j, α j → Bool) (w : ∀ j, α j) :
    failed good w ↔ ∃ j, reached good w j ∧ good j (w j) = false := by
  constructor
  · rintro ⟨j, hj⟩
    let bad := Finset.univ.filter (fun i => good i (w i) = false)
    have hbad : bad.Nonempty := ⟨j, by simpa [bad] using hj⟩
    let first := bad.min' hbad
    have hfirst : first ∈ bad := Finset.min'_mem bad hbad
    refine ⟨first, ?_, by simpa [bad] using hfirst⟩
    intro i hi
    by_contra hgood
    have hf : good i (w i) = false := Bool.eq_false_iff.mpr hgood
    have himem : i ∈ bad := by simpa [bad] using hf
    have hle := Finset.min'_le bad i himem
    exact (not_le_of_gt hi) hle
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

omit [∀ j, Fintype (α j)] in
theorem failure_indicator_le_sum (good : ∀ j, α j → Bool) (w : ∀ j, α j) :
    (if failed good w then (1 : ℝ) else 0) ≤
      ∑ j, if good j (w j) = false then 1 else 0 := by
  by_cases h : failed good w
  · obtain ⟨j, hj⟩ := h
    rw [ite_eq_left (show failed good w from ⟨j, hj⟩)]
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => if good i (w i) = false then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    simpa only [ite_eq_left hj] using hh
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)

/-- The actual first-error union bound used when allocating stage risks. -/
theorem chain_risk_le_sum (p : ∀ j, α j → ℝ) (hp : ∀ j x, 0 ≤ p j x)
    (hs : ∀ j, ∑ x, p j x = 1) (good : ∀ j, α j → Bool) (eps : Fin m → ℝ)
    (hrisk : ∀ j, (∑ x, p j x * if good j x = false then 1 else 0) ≤ eps j) :
    expect p (fun w => if failed good w then 1 else 0) ≤ ∑ j, eps j := by
  calc
    _ ≤ expect p (fun w => ∑ j, if good j (w j) = false then 1 else 0) :=
      expect_mono hp (failure_indicator_le_sum good)
    _ = ∑ j, ∑ x, p j x * if good j x = false then 1 else 0 := by
      rw [expect_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact expect_coordinate p hs j (fun x => if good j x = false then 1 else 0)
    _ ≤ _ := Finset.sum_le_sum (fun j _ => hrisk j)

omit [∀ j, Fintype (α j)] in
theorem stoppedCalls_le_sum (good : ∀ j, α j → Bool) (calls : ∀ j, α j → ℕ)
    (w : ∀ j, α j) : stoppedCalls good calls w ≤ ∑ j, calls j (w j) := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> omega

/-- Expected costs include every reached stage, including the failed one. -/
theorem chain_expected_calls_le_sum (p : ∀ j, α j → ℝ) (hp : ∀ j x, 0 ≤ p j x)
    (hs : ∀ j, ∑ x, p j x = 1) (good : ∀ j, α j → Bool)
    (calls : ∀ j, α j → ℕ) (C : Fin m → ℝ)
    (hcost : ∀ j, (∑ x, p j x * (calls j x : ℝ)) ≤ C j) :
    expect p (fun w => (stoppedCalls good calls w : ℝ)) ≤ ∑ j, C j := by
  calc
    _ ≤ expect p (fun w => ∑ j, (calls j (w j) : ℝ)) := by
      apply expect_mono hp
      intro w
      exact_mod_cast stoppedCalls_le_sum good calls w
    _ = ∑ j, ∑ x, p j x * (calls j x : ℝ) := by
      rw [expect_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact expect_coordinate p hs j (fun x => (calls j x : ℝ))
    _ ≤ _ := Finset.sum_le_sum (fun j _ => hcost j)

omit [∀ j, Fintype (α j)] in
theorem chain_calls_cap (good : ∀ j, α j → Bool) (calls : ∀ j, α j → ℕ)
    (cap : Fin m → ℕ) (hcap : ∀ j x, calls j x ≤ cap j) (w : ∀ j, α j) :
    stoppedCalls good calls w ≤ ∑ j, cap j :=
  (stoppedCalls_le_sum good calls w).trans (Finset.sum_le_sum (fun j _ => hcap j (w j)))

theorem chain_risk_allocation (hm : 0 < m) (p : ∀ j, α j → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (hs : ∀ j, ∑ x, p j x = 1)
    (good : ∀ j, α j → Bool) (delta : ℝ)
    (hrisk : ∀ j, (∑ x, p j x * if good j x = false then 1 else 0) ≤ delta / m) :
    expect p (fun w => if failed good w then 1 else 0) ≤ delta := by
  have h := chain_risk_le_sum p hp hs good (fun _ => delta / m) hrisk
  simpa [mul_div_cancel₀ _ (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')] using h

end
end FiniteStageChain
end PaperMath
