module

public import PaperMath.Common.BinaryGeometry
public import PaperMath.Common.FiniteEntropy

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

/-- Shannon entropy in bits, with the usual zero-mass convention. -/
def entropyBits (p : (ι → ZMod 2) → ℝ) : ℝ := finiteEntropy p / Real.log 2

/-- The entropy deficit d = r - H₂(p) in Lemma A.2. -/
def posteriorDeficit (p : (ι → ZMod 2) → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) - entropyBits p

theorem posteriorDeficit_nonneg (p : (ι → ZMod 2) → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) : 0 ≤ posteriorDeficit p := by
  have h := finiteEntropy_le_log_card p hp hs
  rw [log_card_binaryWords] at h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact sub_nonneg.mpr ((div_le_iff₀ hl).mpr h)

theorem cellDeficit_le_of_half_mass (p : (ι → ZMod 2) → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (G : Set (ι → ZMod 2)) (hG : (1 : ℝ) / 2 ≤ ∑ z ∈ G.toFinset, p z) :
    cellDeficit G ≤ 2 * posteriorDeficit p + 2 := by
  have h := log_card_sub_log_card_le_of_half_mass p hp hs G.toFinset hG
  rw [log_card_binaryWords] at h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right h hl.le
  simpa only [cellDeficit, posteriorDeficit, entropyBits, Real.logb, add_div,
    sub_div, mul_div_assoc, div_self hl.ne', mul_one] using hdiv

theorem posteriorDeficit_singleton (p : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2)
    (hs : ∑ x, p x = 1) (hsupport : ∀ x, x ≠ z → p x = 0) :
    posteriorDeficit p = (Fintype.card ι : ℝ) := by
  simp [posteriorDeficit, entropyBits, finiteEntropy_eq_zero_of_singleton_support p z hs hsupport]

end
end PaperMath
