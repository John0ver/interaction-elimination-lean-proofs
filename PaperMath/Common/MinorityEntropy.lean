module

public import PaperMath.Common.PaidEntropy
public import PaperMath.Common.C2Numerics

/-! A quantitative form of the small-alphabet test in B.46–B.48.
At most one root is predicted for free. All other roots carry a ten-bit
penalty. This bound holds conditionally on any finite starting information. -/
@[expose] public section
namespace PaperMath.TranscriptEntropy
noncomputable section
open FiniteConditioning
open scoped Classical
variable {α β Ω : Type*} [Fintype α] [Fintype β] [Fintype Ω]

def miss (D : α → Prop) (x : α) : ℝ := if D x then 0 else 1

theorem entropy_single_choice (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hcard : Fintype.card α ≤ 16) (D : α → Prop)
    (hone : ∀ x y, D x → D y → x = y) :
    finiteEntropy p ≤ (1/32 + 10 * ∑ x, p x * miss D x) * Real.log 2 := by
  let q := fun x => (1/1024:ℝ) + if D x then 63/64 else 0
  have hq (x) : 0 < q x := by unfold q; split_ifs <;> norm_num
  have hsum : (∑ x, q x) ≤ 1 := by
    have hD : (Finset.univ.filter D).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      exact hone x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hD' : ((Finset.univ.filter D).card:ℝ) ≤ 1 := by exact_mod_cast hD
    have hn : (Fintype.card α : ℝ) ≤ 16 := by exact_mod_cast hcard
    unfold q
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul]
    linarith
  have hcode (x) : -Real.log (q x) ≤ (1/32 + 10 * miss D x) * Real.log 2 := by
    have h2 : 2/3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    by_cases h : D x
    · have h1 : 63/64 ≤ q x := by simp [q,h]
      have hlog := Real.log_le_log (by norm_num) h1
      have h8 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64/63)
      rw [show (64/63:ℝ) = (63/64 : ℝ)⁻¹ by norm_num,Real.log_inv] at h8
      simp only [miss,h,ite_true]
      linarith
    · rw [show q x = (1/2:ℝ)^10 by norm_num [q,h],PrefixCommunication.log_half_pow]
      norm_num [miss,h]
      linarith
  apply (entropy_le_cross p q hp hs hq hsum).trans
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => mul_le_mul_of_nonneg_left (hcode x) (hp x))).trans
  have he (x) : p x * ((1/32 + 10 * miss D x) * Real.log 2) =
      (p x * (1/32) + 10 * (p x * miss D x)) * Real.log 2 := by ring
  simp_rw [he]
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,one_mul]

theorem conditional_single_choice (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (f : Ω → α) (g : Ω → β) (hcard : Fintype.card β ≤ 16) (hit : Ω → Prop)
    (hone : ∀ x y, f x = f y → hit x → hit y → g x = g y) :
    (∑ c, marginal p f c * finiteEntropy (conditional p f g c)) ≤
      (1/32 + 10 * ∑ x, p x * miss hit x) * Real.log 2 := by
  let D := fun c z => ∃ u, f u = c ∧ g u = z ∧ hit u
  have hD (c : α) (z w : β) (hz : D c z) (hw : D c w) : z = w := by
    obtain ⟨x,hx,rfl,ht⟩ := hz
    obtain ⟨y,hy,rfl,hu⟩ := hw
    exact hone x y (hx.trans hy.symm) ht hu
  have hmiss (x) : miss (D (f x)) (g x) ≤ miss hit x := by
    by_cases h : hit x
    · have he : D (f x) (g x) := ⟨x,rfl,rfl,h⟩
      simp [miss,h,he]
    · unfold miss
      split_ifs <;> norm_num
  have hpoint (c : α) :
      marginal p f c * finiteEntropy (conditional p f g c) ≤
      (marginal p f c * (1/32) + 10 * (marginal p f c *
        ∑ z, conditional p f g c z * miss (D c) z)) * Real.log 2 := by
    by_cases hz : marginal p f c = 0
    · simp [hz]
    have he := entropy_single_choice _ (conditional_nonneg hp f g c) (conditional_sum p f g c hz)
      hcard (D c) (hD c)
    exact (mul_le_mul_of_nonneg_left he (marginal_nonneg hp f c)).trans_eq (by ring)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpoint c)).trans
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    marginal_sum, hs,one_mul,conditional_expect hp f g (fun c z => miss (D c) z)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmiss x) (hp x)) (by norm_num)) _

end
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α]

/-- B.47 with the displayed 3/16 upper bound. It suffices that the
aggregate mass outside a single root be at most 1/64. -/
theorem appendix_B47 (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hcard : Fintype.card α ≤ 16) (a : α) (htail : 1 - p a ≤ 1/64) :
    finiteEntropy p ≤ (3/16) * Real.log 2 := by
  have hm : (∑ x, p x * miss (fun z => z = a) x) = 1 - p a := by
    have hpt (x) : p x * miss (fun z => z = a) x = p x - if x = a then p x else 0 := by
      by_cases h : x = a <;> simp [miss,h]
    simp_rw [hpt,Finset.sum_sub_distrib,hs]
    simp
  apply (entropy_single_choice p hp hs hcard (fun z => z = a) (fun x y hx hy => hx.trans hy.symm)).trans
  rw [hm]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le

theorem two_heavy_roots (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hc : Fintype.card α ≤ 16) (he : Real.log 2 / 2 ≤ finiteEntropy p) :
    ∃ a b, a ≠ b ∧ 1/16 ≤ p a ∧ 1/1024 ≤ p b := by
  have hcard : (Fintype.card α : ℝ) ≤ 16 := by exact_mod_cast hc
  have ha : ∃ a, 1/16 ≤ p a := by
    by_contra! h
    have hn : (Finset.univ : Finset α).Nonempty := by
      by_contra h'
      rw [Finset.not_nonempty_iff_eq_empty.mp h',Finset.sum_empty] at hs
      norm_num at hs
    have ht := Finset.sum_lt_sum_of_nonempty hn (fun i _ => h i)
    rw [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
    linarith
  obtain ⟨a,ha⟩ := ha
  by_contra! h
  have hpt (x) : p x ≤ (if x = a then p x else 0) + 1/1024 := by
    by_cases hx : x = a
    · simp [hx]
    · rw [ite_eq_right hx]
      linarith [h a x (Ne.symm hx) ha]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
  rw [hs,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
  have hl := appendix_B47 p hp hs hc a (by linarith)
  linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]

end

end PaperMath.TranscriptEntropy
