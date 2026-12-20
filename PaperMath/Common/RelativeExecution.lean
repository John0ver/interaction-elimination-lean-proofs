module

public import PaperMath.Common.RelativeLabels
public import PaperMath.Common.RelativeWeights

/-! F.18–F.20. Pointwise failure and mean charges of the complete ordered execution, including proposals on wrong roots, all reached retries and fallback. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH LinearStageExecution LinearStageLessons Fees FixedLesson
variable {m r : ℕ}

variable (m : ℕ) (hr : 16 ≤ r+1) (C : Code r) (B : Code (r+1))

theorem access : (job m hr).Access (2 * (job m hr).uSum) :=
  (job m hr).access_of_regime (matched_job m hr) (regime m hr)
    ((psi_upper m hr).trans (by linarith only [(job m hr).one_le_uSum]))

theorem execution :
    let W := job m hr
    ∃ P : W.Scheme (V C B m),
      P.lesson = lesson C B m ∧ W.Performance P (2 * W.uSum) := by
  let W := job m hr
  have hR : 1 ≤ Fintype.card (World m r) := le_trans (by decide : 1 ≤ 16) W.large
  obtain ⟨hm,hmr⟩ := D2.block_count_bounds W.stage W.nonempty hR
  have ha := access m hr
  obtain ⟨P,hl,hcap⟩ := capped_plan_for W.M W.stage (V C B m) (lesson C B m)
    W.nonempty W.large hm hmr W.p W.noise W.δpos ha.1
  have ht : 1 ≤ 2 * W.uSum := by linarith only [W.one_le_uSum]
  exact ⟨P,hl,P.lesson.matrix_independent,P.lesson.matrix_legal,P.lesson.record_factorization,
    P.lesson.matrix_rank,hcap,P.record_risk hm,
    scheme_upper P hR W.wpos.le W.γpos.le ha.2.1.2 ht (charge C B m hr) ha.2.2⟩

theorem actual_fee (P : (job m hr).Scheme (V C B m)) (x : World m r → ZMod 2) :
    let W := job m hr
    P.meanFee W.w W.γ x = C.h + (m:ℝ)*B.h + W.w * P.meanCalls x ∧
    W.w * P.meanCalls x ≤ W.w * ((2^34:ℝ) *
      (W.L * total m r + acq (m+1) (r+1) + W.L / (Fintype.card (World m r):ℝ)^2)) := by
  let W := job m hr
  have hR : 1 ≤ Fintype.card (World m r) := le_trans (by decide : 1 ≤ 16) W.large
  constructor
  · rw [P.meanFee_eq]
    change 1 * size (V C B m) + W.w * P.meanCalls x = _
    rw [real_length,one_mul]
  · have hf := P.record_expected_calls x
    change P.meanCalls x ≤ ∑ j, Bound (A m r) (time m r) W.δ j (V C B m) at hf
    rw [sum_bound (A m r) (time m r) (V C B m) W.δ hR] at hf
    apply mul_le_mul_of_nonneg_left _ W.wpos.le
    apply hf.trans
    change (2^34:ℝ) * (W.L * mass (V C B m) + W.proposal + W.L / _) ≤ _
    rw [(confidence_requirements m hr).2.2.2]
    have hL : 0 ≤ W.L := (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (access m hr).1
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (mass_bound C B m) hL) le_rfl) le_rfl) (by norm_num)

theorem cost_terms :
    let W := job m hr
    W.w * (W.L * total m r) = Real.log 2 * total m r ∧
    W.w * W.proposal ≤ Real.log 2 / 32 * Real.sqrt (r+1:ℕ) ∧
    W.w * (W.L / (Fintype.card (World m r):ℝ)^2) =
      Real.log 2 / (Fintype.card (World m r):ℝ)^2 ∧
    Real.log 2 / (Fintype.card (World m r):ℝ)^2 ≤ Real.log 2 := by
  let W := job m hr
  have hp : W.w * W.L = Real.log 2 := price_eq (Nat.succ_pos _) (Nat.succ_pos _)
  have hR : (1:ℝ) ≤ Fintype.card (World m r) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 16) W.large)
  refine ⟨by rw [← mul_assoc,hp],?_,
    by rw [← mul_div_assoc,hp],
    div_le_self (Real.log_nonneg (by norm_num)) (one_le_pow₀ hR)⟩
  rw [(confidence_requirements m hr).2.2.2]
  exact appendix_F45 (Nat.succ_pos _) (Nat.succ_pos _)

end
end PaperMath.Relative
