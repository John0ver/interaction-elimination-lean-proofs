module

public import PaperMath.Common.CalibrationWorkflow

/-! F.1 and F.3. Exact ceiling characterizations and price identities. -/
@[expose] public section
namespace PaperMath.Calibration.Reveal
noncomputable section
open scoped Classical
open FixedLesson


theorem root_iff (r t : ℕ) : BCH.root r ≤ t ↔ r ≤ t^2 := by
  rw [BCH.root,Nat.ceil_le,Real.sqrt_le_iff]
  simp only [Nat.cast_nonneg,true_and]
  norm_cast

theorem ell_iff (r t : ℕ) : BCH.ell r ≤ t ↔ r+1 ≤ 2^t := by
  rw [BCH.ell,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

/-- The ceiling in F.1 has exactly the power comparison used after F.3. -/
theorem s_iff (r t : ℕ) : s r ≤ t ↔ (r+1)^r ≤ 2^(t^2) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [s,residualScale,Nat.ceil_le,Real.sqrt_le_iff,Real.logb,
    ← mul_div_assoc,div_le_iff₀ h]
  simp only [Nat.cast_nonneg,true_and]
  have he := Real.log_le_log_iff
    (by positivity : 0 < ((r:ℝ)+1)^r) (by positivity : 0 < (2:ℝ)^(t^2))
  rw [Real.log_pow,Real.log_pow,Nat.cast_pow] at he
  rw [he]
  norm_cast

theorem s_minimal (r : ℕ) : IsLeast {t : ℕ | (r+1)^r ≤ 2^(t^2)} (s r) :=
  ⟨(s_iff _ _).mp le_rfl,fun _ ht => (s_iff _ _).mpr ht⟩

variable {m r : ℕ} (B : BCH.Setup m r 1) (P : Mask m r (h r))

/-- All prices and the confidence parameter at the unit price of F.3. -/
theorem appendix_F3 :
    let W := work B P
    let b := 32 * (m+1) * BCH.root r * BCH.ell r
    W.δ = ((1 / 2^b : ℚ):ℝ) ∧ W.w = ((1 / b : ℚ):ℝ) ∧ W.γ = 1 ∧
    (∀ i, W.p i = 1/4) ∧ W.L = b * Real.log 2 ∧ W.w * W.L / W.γ = Real.log 2 ∧
    1/2 ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ 2 := by
  intro W b
  obtain ⟨hd,hw⟩ := BCH.inputs (m+1) r
  have he : W.w * W.L / W.γ = Real.log 2 := by
    change 1 * BCH.price (m+1) r * BCH.L (m+1) r / 1 = _
    rw [one_mul,div_one,BCH.price_eq (Nat.succ_pos _) B.pos]
  refine ⟨hd,?_,rfl,fun _ => rfl,BCH.L_eq _ _,he,?_⟩
  · exact (one_mul _).trans hw
  · rw [he]
    constructor <;> linarith [two_thirds_lt_log_two,Real.log_two_lt_d9]

end
end PaperMath.Calibration.Reveal
