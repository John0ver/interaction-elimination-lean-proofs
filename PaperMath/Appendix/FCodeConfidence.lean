module

public import PaperMath.Common.BCHExperiment

/-! F.34–F.35 and F.41–F.43. Explicit price identities and the geometric confidence comparison for every mask. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open scoped Classical
open Masked FixedLesson


namespace Setup
variable {r m : ℕ} {γ : ℝ} (B : Setup m r γ) (C : Code r)
  (P : Mask m r (Fin C.h))

theorem code_confidence :
    let W := B.job C.H P
    W.phi ≤ (4 / Real.log 2) * scale m r ∧
    (4 / Real.log 2) * scale m r ≤ W.L ∧
    Real.log (((m*r:ℕ):ℝ)+1) ≤ m * Real.log ((r:ℝ)+1) ∧
    (m:ℝ) * Real.log ((r:ℝ)+1) ≤ scale m r ∧ scale m r ≤ W.L := by
  intro W
  have hl := (appendix_F42 m B.pos).1
  have hs := scale_nonneg m r
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 4 / Real.log 2 ≤ 32 := by
    rw [div_le_iff₀ h2]
    linarith [two_thirds_lt_log_two]
  have hr : (1:ℝ) ≤ r := by exact_mod_cast B.pos
  have hx : ((m*r:ℕ):ℝ)+1 ≤ ((r:ℝ)+1)^m := by
    rw [Nat.cast_mul,add_comm,add_comm (r:ℝ)]
    exact one_add_mul_le_pow (by linarith) _
  have hb := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hb
  refine ⟨?_,(mul_le_mul_of_nonneg_right h4 hs).trans hl,hb,
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_sqrt.mpr hr)) (Real.log_nonneg (by simp)),?_⟩
  · obtain ⟨_,ha,hb',hc⟩ := C.appendix_F41 P B.pos
    refine (ha.trans (hb'.trans hc)).trans ?_
    have h1 := one_le_logb_two_succ B.pos
    have h : Real.sqrt (Real.logb 2 ((r:ℝ)+1)) ≤ Real.logb 2 ((r:ℝ)+1) :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h1,le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)⟩
    rw [residualScale,Real.sqrt_mul (Nat.cast_nonneg _)]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) (by positivity : (0:ℝ) ≤ 4 * m)).trans
    rw [scale,Real.logb]
    exact le_of_eq (by ring)
  · change scale m r ≤ L m r
    linarith


theorem code_prices :
    let W := B.job C.H P
    W.δ = ((1 / 2^budget m r:ℚ):ℝ) ∧
    W.w = γ * ((1 / budget m r:ℚ):ℝ) ∧ (∀ i, W.p i = 1/4) ∧
    W.L = budget m r * Real.log 2 ∧ W.w * W.L / W.γ = Real.log 2 ∧
    1/2 ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ 2 := by
  intro W
  obtain ⟨ha,hb⟩ := inputs m r
  have he : W.w * W.L / W.γ = Real.log 2 := by
    change γ * price m r * L m r / γ = _
    rw [mul_assoc,price_eq B.blocks B.pos,mul_div_cancel_left₀ _ B.positive.ne']
  refine ⟨ha,congrArg (γ * ·) hb,fun _ => rfl,L_eq _ _,he,?_⟩
  rw [he]
  constructor <;> linarith [two_thirds_lt_log_two,Real.log_two_lt_d9]

end Setup

end
end PaperMath.BCH
