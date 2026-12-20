module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace PaperMath

noncomputable section

variable {α : Type*}

/-- Shannon entropy in natural logarithm units on a finite type. -/
def finiteEntropy [Fintype α] (p : α → ℝ) : ℝ := ∑ x, Real.negMulLog (p x)

private lemma mul_negMulLog_inv_mul (n q : ℝ) (hn : n ≠ 0) :
    n * Real.negMulLog (n⁻¹ * q) = Real.negMulLog q + q * Real.log n := by
  rw [Real.negMulLog_mul]
  simp only [Real.negMulLog, Real.log_inv]
  field_simp
  ring

/-- A finite collection of nonnegative masses has entropy at most that of equal masses. -/
theorem sum_negMulLog_le_mass_log_card (S : Finset α) (p : α → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) :
    ∑ x ∈ S, Real.negMulLog (p x) ≤
      Real.negMulLog (∑ x ∈ S, p x) + (∑ x ∈ S, p x) * Real.log (S.card : ℝ) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hw : ∑ _x ∈ S, (S.card : ℝ)⁻¹ = 1 := by
    simp [hn.ne']
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := p)
    (fun _ _ => inv_nonneg.mpr hn.le) hw (fun x hx => hp x hx)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hm := mul_le_mul_of_nonneg_left hj hn.le
  rw [mul_negMulLog_inv_mul _ _ hn.ne'] at hm
  simpa only [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] using hm

/-- Entropy is bounded by the logarithm of the number of possible outcomes. -/
theorem finiteEntropy_le_log_card [Fintype α] (p : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    finiteEntropy p ≤ Real.log (Fintype.card α : ℝ) := by
  simpa [finiteEntropy, hs] using
    sum_negMulLog_le_mass_log_card Finset.univ p (fun x _ => hp x)

/-- A probability mass concentrated at one point has zero entropy. -/
theorem finiteEntropy_eq_zero_of_singleton_support [Fintype α] (p : α → ℝ) (z : α)
    (hs : ∑ x, p x = 1) (hsupport : ∀ x, x ≠ z → p x = 0) :
    finiteEntropy p = 0 := by
  classical
  have hz : p z = 1 := by
    rw [Finset.sum_eq_single z] at hs
    · exact hs
    · intro x _ hx
      exact hsupport x hx
    · simp
  unfold finiteEntropy
  rw [Finset.sum_eq_single z]
  · simp [hz]
  · intro x _ hx
    simp [hsupport x hx]
  · simp

/-- A set carrying at least half the mass cannot have an excessive cardinality deficit. -/
theorem log_card_sub_log_card_le_of_half_mass [Fintype α] (p : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (G : Finset α) (hhalf : (1 : ℝ) / 2 ≤ ∑ x ∈ G, p x) :
    Real.log (Fintype.card α : ℝ) - Real.log (G.card : ℝ) ≤
      2 * (Real.log (Fintype.card α : ℝ) - finiteEntropy p) + 2 * Real.log 2 := by
  classical
  have hG : G.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hzero
    norm_num [hzero] at hhalf
  have hsum : (∑ x ∈ G, p x) + (∑ x ∈ Gᶜ, p x) = 1 := by
    rw [Finset.sum_add_sum_compl, hs]
  have hcomp : (∑ x ∈ Gᶜ, p x) = 1 - ∑ x ∈ G, p x := by linarith
  have hnonneg : 0 ≤ 1 - ∑ x ∈ G, p x := by
    rw [← hcomp]
    exact Finset.sum_nonneg (fun x _ => hp x)
  have hlogG : Real.log (G.card : ℝ) ≤ Real.log (Fintype.card α : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast hG.card_pos
    · exact_mod_cast G.card_le_univ
  have hlogC : Real.log (Gᶜ.card : ℝ) ≤ Real.log (Fintype.card α : ℝ) := by
    by_cases hz : Gᶜ.card = 0
    · simpa [hz] using Real.log_natCast_nonneg (Fintype.card α)
    · apply Real.log_le_log
      · exact_mod_cast Nat.pos_of_ne_zero hz
      · exact_mod_cast Gᶜ.card_le_univ
  have hbound := add_le_add
    (sum_negMulLog_le_mass_log_card G p (fun x _ => hp x))
    (sum_negMulLog_le_mass_log_card Gᶜ p (fun x _ => hp x))
  rw [Finset.sum_add_sum_compl, hcomp] at hbound
  change finiteEntropy p ≤ _ at hbound
  have hbinary : Real.negMulLog (∑ x ∈ G, p x) +
      Real.negMulLog (1 - ∑ x ∈ G, p x) ≤ Real.log 2 := by
    rw [← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    exact Real.binEntropy_le_log_two
  have hcomplog := mul_le_mul_of_nonneg_left hlogC hnonneg
  have hdeficit := mul_nonneg (sub_nonneg.mpr hhalf) (sub_nonneg.mpr hlogG)
  nlinarith

end
end PaperMath
