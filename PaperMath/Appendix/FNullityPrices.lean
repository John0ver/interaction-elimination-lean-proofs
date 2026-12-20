module

public import PaperMath.Appendix.F1

/-! F.29–F.30. Expected fee before price substitution and both proposal inequalities. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open scoped Classical
open FixedLesson LinearStageExecution
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)
local instance priceStateEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

/-- F.29 before any substitution of prices or any bound on the
proposal term. The coefficient is independent of the partition. -/
theorem before_prices [Fintype ρ] (D : W.Lifts) (P : W.Scheme (W.checkFamily D))
    (hL : 0 ≤ W.L) (x : ι → ZMod 2) :
    P.meanFee W.w W.γ x ≤ (2^34:ℝ) *
      (4 * (W.γ + W.w * W.L) * (W.d + W.uSum) + W.w * W.proposal +
        W.w * W.L / (Fintype.card ι:ℝ)^2) := by
  let V := W.checkFamily D
  have hr : 1 ≤ Fintype.card ι := by have := W.large; omega
  have hc : size V + mass V ≤ W.d + 4 * W.uSum := by
    rw [cost_split]
    exact W.checkFamily_cost D
  have hd : 0 ≤ W.d := deficiency_nonneg _
  have hn := mass_nonneg V
  have hs := size_nonneg V
  have hb : size V ≤ 4 * (W.d + W.uSum) := by linarith
  have ht : mass V ≤ 4 * (W.d + W.uSum) := by linarith
  apply (P.appendix_F29 hr W.wpos.le W.γ x).trans
  change W.γ * size V + W.w * ((2^34:ℝ) *
    (W.L * mass V + W.proposal + W.L/(Fintype.card ι:ℝ)^2)) ≤ _
  rw [mul_div_assoc W.w W.L]
  linarith only [mul_le_mul_of_nonneg_left hb W.γpos.le,
    mul_nonneg W.γpos.le hs,mul_le_mul_of_nonneg_left ht (mul_nonneg W.wpos.le hL)]

/-- F.30 with the intermediate division by L. -/
theorem proposal_chain (hp : W.Access (W.d + W.uSum)) :
    W.w * W.proposal ≤ 2 * W.γ * W.proposal / W.L ∧
      2 * W.γ * W.proposal / W.L ≤ 128 * W.γ * (W.d + W.uSum) := by
  have hl : 0 < W.L := lt_of_lt_of_le (Real.log_pos (by
    have h : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast W.large
    linarith)) hp.1
  have hP : 0 ≤ W.proposal := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by simp))
  rw [le_div_iff₀ hl,div_le_iff₀ hl]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hp.2.1.2 hP]
  · linarith only [mul_le_mul_of_nonneg_left hp.2.2 W.γpos.le]

end
end PaperMath.Fees.Workflow
