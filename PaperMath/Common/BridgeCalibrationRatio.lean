module

public import PaperMath.Common.BridgeSilentFee
public import PaperMath.Common.BridgeRelative
public import PaperMath.Appendix.FCalibrationParameters

/-! F.2, N.9. Explicit two-sided ratios of both baselines to each of the three optima. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson Calibration Calibration.Reveal


namespace Baseline

variable {m r : ℕ} {γ : ℝ} (B : BCH.Setup m r γ) (hr : 64 ≤ r)
  (P : Mask m r (h r))

include B hr in
theorem ratio {c v : ℝ} (hc : γ * N m r / 8 ≤ c) (hc' : c ≤ 400 * γ * N m r)
    (hv : small * γ * target m r ≤ v) (hv' : v ≤ 2 * constant * γ * target m r) :
    (r:ℝ) / (32 * constant * s r) ≤ c / v ∧
      c / v ≤ 400 * (r:ℝ) / (small * s r) := by
  have hs : (0:ℝ) < s r := Nat.cast_pos.mpr (ceil_bounds B.pos).1
  have ht : 0 < target m r := zero_lt_one.trans_le (target_pos _ _)
  have hg := B.positive
  have hk := constant_pos
  have ha := small_pos
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  obtain ⟨_,_,hu,hl⟩ := counts B hr
  constructor
  · rw [div_le_div_iff₀ (by positivity) hv0]
    calc
      _ ≤ (r:ℝ) * (2 * constant * γ * target m r) := by gcongr
      _ = 2 * constant * γ * ((r:ℝ) * target m r) := by ring
      _ ≤ 2 * constant * γ * (2 * (N m r:ℝ) * s r) := by gcongr
      _ = γ * N m r / 8 * (32 * constant * s r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [div_le_div_iff₀ hv0 (by positivity)]
    calc
      _ ≤ 400 * γ * N m r * (small * s r) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = 400 * γ * small * ((N m r:ℝ) * s r) := by ring
      _ ≤ 400 * γ * small * ((r:ℝ) * target m r) := by gcongr
      _ = 400 * (r:ℝ) * (small * γ * target m r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

include hr in
theorem appendix_F_baselines :
    let W := work B P
    let S := classes W
    let c₀ := optimum (silent W)
    let c₁ := worst (Literal.profile B P)
    (γ * N m r / 8 ≤ c₀ ∧ c₀ ≤ 400 * γ * N m r) ∧
    (γ * N m r / 8 ≤ c₁ ∧ c₁ ≤ 400 * γ * N m r) ∧
    ∀ c ∈ ({c₀,c₁} : Set ℝ), ∀ v ∈ ({S.ad,S.pre,S.lin} : Set ℝ),
      (r:ℝ) / (32 * constant * s r) ≤ c / v ∧
      c / v ≤ 400 * (r:ℝ) / (small * s r) := by
  intro W S c₀ c₁
  have hL : 8 * Real.log ((Fintype.card (Pos m r):ℝ)+1) ≤ W.L := by
    rw [Calibration.card]
    change 8 * Real.log ((N m r:ℝ)+1) ≤ L m r
    obtain ⟨_,hl,hu⟩ := log_total m B.pos
    have hp : 0 ≤ Λ m r := BCH.scale_nonneg (m+1) r
    linarith only [hl,hu,(price_bounds m B.pos).1,hp]
  obtain ⟨ha,hb⟩ := silent_fee W (matched B P) hL
  rw [Calibration.card] at ha hb
  have h₀ : γ / (4 * Real.log 7) * N m r ≤ c₀ := ha
  have h₁ : c₀ ≤ 112 * γ * N m r := hb
  have hg := B.positive
  have hk : γ / 8 ≤ γ / (4*Real.log 7) := by
    have h7 := Real.log_pos (show (1:ℝ) < 7 by norm_num)
    exact div_le_div_of_nonneg_left hg.le (by positivity)
      (by linarith [BSC.log_seven_lt_two])
  have hp : 0 ≤ γ * N m r := by positivity
  have h₀' : γ * N m r / 8 ≤ c₀ ∧ c₀ ≤ 400 * γ * N m r := by
    have he := (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (N m r))).trans h₀
    constructor <;> linarith only [he,h₁,hp]
  have h₁' : γ * N m r / 8 ≤ c₁ ∧ c₁ ≤ 400 * γ * N m r := by
    obtain ⟨h1,h2⟩ := Literal.fee B hr P
    exact ⟨le_trans (by linarith only [hp]) h1,h2⟩
  refine ⟨h₀',h₁',?_⟩
  obtain ⟨D⟩ := W.family_exists
  obtain ⟨lo,hap,hpl,hi⟩ := deployment B hr P D
  intro c hc v hv
  have hc' : γ * N m r / 8 ≤ c ∧ c ≤ 400 * γ * N m r := by
    rcases (show c = c₀ ∨ c = c₁ from hc) with rfl | rfl
    · exact h₀'
    · exact h₁'
  apply ratio B hr hc'.1 hc'.2
  · rcases (show v = S.ad ∨ v = S.pre ∨ v = S.lin from hv) with rfl | rfl | rfl
    · exact lo
    · exact lo.trans hap
    · exact lo.trans (hap.trans hpl)
  · rcases (show v = S.ad ∨ v = S.pre ∨ v = S.lin from hv) with rfl | rfl | rfl
    · exact hap.trans (hpl.trans hi)
    · exact hpl.trans hi
    · exact hi

end Baseline

end
end PaperMath.Bridge
