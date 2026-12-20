module

public import PaperMath.Common.StageEntropy

/-! B.40 and B.41 for finite distributions, including null contexts.
Weighted conditional entropy decreases if mass is discarded or if the
conditioning variable determines the old view on the remaining support. -/
@[expose] public section
namespace PaperMath.TranscriptEntropy
noncomputable section
open FiniteConditioning
open scoped Classical
variable {Ω α β κ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype κ]
  {p q : Ω → ℝ}

def weighted (p : Ω → ℝ) (f : Ω → α) (r : Ω → β) : ℝ :=
  ∑ a, marginal p f a * finiteEntropy (conditional p f r a)

theorem weighted_eq (hp : ∀ x, 0 ≤ p x) (f : Ω → α) (r : Ω → β) :
    weighted p f r = ∑ x, p x * (-Real.log (conditional p f r (f x) (r x))) := by
  have h := conditional_expect hp f r (fun v z => -Real.log (conditional p f r v z))
  simpa only [weighted,finiteEntropy,Real.negMulLog,mul_neg,neg_mul] using h

theorem supported_cross (u v : β → ℝ) (hu : ∀ z, 0 ≤ u z) (hs : ∑ z, u z = 1)
    (hv : ∀ z, 0 ≤ v z) (ht : ∑ z, v z ≤ 1) (hh : ∀ z, 0 < u z → 0 < v z) :
    finiteEntropy u ≤ ∑ z, u z * (-Real.log (v z)) := by
  have hl (z) : Real.negMulLog (u z) ≤ u z * (-Real.log (v z)) + (v z - u z) := by
    rcases (hu z).eq_or_lt with h|h
    · simpa [← h] using hv z
    have h' := Real.log_le_sub_one_of_pos (div_pos (hh z h) h)
    rw [Real.log_div (hh z h).ne' h.ne'] at h'
    have h'' := mul_le_mul_of_nonneg_right h' h.le
    rw [sub_mul (v z / u z),div_mul_cancel₀ _ h.ne'] at h''
    unfold Real.negMulLog
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hl z)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hs] at h
  exact h.trans (add_le_of_nonpos_right (sub_nonpos.mpr ht))

omit [Fintype α] in
theorem marginal_witness (f : Ω → α) (v : α) (h : 0 < marginal p f v) :
    ∃ x, 0 < p x ∧ f x = v := by
  by_contra! hn
  apply h.not_ge
  apply Finset.sum_nonpos
  intro x _
  split_ifs with he
  · exact le_of_not_gt fun ht => hn x ht he
  · exact le_rfl

omit [Fintype α] [Fintype β] in
theorem posterior_pos (hp : ∀ x, 0 ≤ p x) (f : Ω → α) (r : Ω → β) (x : Ω)
    (h : 0 < p x) : 0 < conditional p f r (f x) (r x) :=
  div_pos (h.trans_le (mass_le_marginal hp (fun t => (f t,r t)) x))
    (h.trans_le (mass_le_marginal hp f x))

omit [Fintype α] in
theorem conditional_subunit (p : Ω → ℝ) (f : Ω → α) (r : Ω → β) (a : α) :
    ∑ b, conditional p f r a b ≤ 1 := by
  by_cases h : marginal p f a = 0
  · simp [conditional,h]
  · exact (conditional_sum p f r a h).le

theorem weighted_refinement (hp : ∀ x, 0 ≤ p x) (hpq : ∀ x, p x ≤ q x)
    (f : Ω → α) (g : Ω → κ) (r : Ω → β) (d : α → κ)
    (hd : ∀ x, 0 < p x → d (f x) = g x) : weighted p f r ≤ weighted q g r := by
  have hq (x) := (hp x).trans (hpq x)
  let v := fun a z => conditional q g r (d a) z
  have hc (a z) (h : 0 < conditional p f r a z) : 0 < v a z := by
    have hm : 0 < marginal p (fun x => (f x,r x)) (a,z) := by
      by_contra! hh
      exact h.not_ge (div_nonpos_of_nonpos_of_nonneg hh (marginal_nonneg hp f a))
    obtain ⟨x,hx,he⟩ := marginal_witness _ _ hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    unfold v
    rw [hd x hx]
    exact posterior_pos hq _ _ _ (hx.trans_le (hpq x))
  have ht (a) : marginal p f a * finiteEntropy (conditional p f r a) ≤
      marginal p f a * ∑ z, conditional p f r a z * (-Real.log (v a z)) := by
    by_cases h : marginal p f a = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left
      (supported_cross _ _ (conditional_nonneg hp _ _ _) (conditional_sum p f r a h)
        (conditional_nonneg hq _ _ _) (conditional_subunit q _ _ _) (hc a))
      (marginal_nonneg hp _ _)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ht a)
  rewrite [conditional_expect hp f r (fun a z => -Real.log (v a z))] at hu
  rw [weighted_eq hq]
  apply hu.trans
  apply Finset.sum_le_sum
  intro x _
  have hz := neg_nonneg.mpr (Real.log_nonpos (conditional_nonneg hq g r (g x) (r x))
    (conditional_le_one hq g r (g x) (r x)))
  rcases (hp x).eq_or_lt with he|he
  · rw [← he,zero_mul]
    exact mul_nonneg (hq x) hz
  · unfold v
    rw [hd x he]
    exact mul_le_mul_of_nonneg_right (hpq x) hz

theorem appendix_B40 (hp : ∀ x, 0 ≤ p x) (hpq : ∀ x, p x ≤ q x) (g : Ω → κ)
    (r : Ω → β) : weighted p g r ≤ weighted q g r :=
  weighted_refinement hp hpq g g r id (fun _ _ => rfl)

theorem appendix_B41 (hp : ∀ x, 0 ≤ p x) (f : Ω → α) (g : Ω → κ)
    (r : Ω → β) (d : α → κ) (hd : ∀ x, 0 < p x → d (f x) = g x) :
    weighted p f r ≤ weighted p g r :=
  weighted_refinement hp (fun _ => le_rfl) f g r d hd

end
end PaperMath.TranscriptEntropy
