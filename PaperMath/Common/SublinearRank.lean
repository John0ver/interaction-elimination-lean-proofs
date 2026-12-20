module

public import PaperMath.Common.AdviceNumerics
public import PaperMath.Common.ConfidenceScale

/-! The numerical step of J.5. The width threshold depends only
on epsilon, not on the matrix or the observation probabilities. -/
@[expose] public section
namespace PaperMath.RankLesson
noncomputable section
open Filter Advice
open scoped Classical
variable {ε n : ℝ} {R h : ℕ}

def Large (ε : ℝ) (R : ℕ) := 16 ≤ R ∧ Real.log 64 ≤ ε / 2 * Real.log R

theorem eventually_large (hε : 0 < ε) : ∀ᶠ R in atTop, Large ε R := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 16,h.eventually
    (eventually_ge_atTop (Real.log 64 / (ε/2)))] with R hr hl
  exact ⟨hr,(div_le_iff₀' (by positivity : 0 < ε/2)).mp hl⟩

theorem appendix_J46 (he : ε < 1) (hr : Large ε R)
    (hh : (h:ℝ) ≤ (R:ℝ)^(1-ε)) :
    (h:ℝ)+1 ≤ 2*(R:ℝ)^(1-ε) ∧
    ε/2 * Real.log R ≤ ε*Real.log R - Real.log 64 ∧
    ε*Real.log R - Real.log 64 ≤ Real.log ((R:ℝ)/(32*((h:ℝ)+1))) := by
  have hR : (16:ℝ) ≤ R := by exact_mod_cast hr.1
  have hp : 0 < (R:ℝ) := by linarith
  have ht := Real.one_le_rpow (by linarith : (1:ℝ) ≤ R) (sub_nonneg.mpr he.le)
  have h1 : (h:ℝ)+1 ≤ 2*(R:ℝ)^(1-ε) := by linarith
  have h2 := Real.log_le_log (by positivity : (0:ℝ)<32*((h:ℝ)+1))
    (by linarith : 32*((h:ℝ)+1) ≤ 64*(R:ℝ)^(1-ε))
  rw [Real.log_mul (by norm_num : (64:ℝ) ≠ 0) (by positivity),Real.log_rpow hp] at h2
  rw [Real.log_div hp.ne' (by positivity)]
  exact ⟨h1,by linarith [hr.2],by linarith⟩

theorem reads_lower (he : ε < 1) (hr : Large ε R)
    (hh : (h:ℝ) ≤ (R:ℝ)^(1-ε)) (hk : target R h ≤ 16*n+1) :
    ε / (64*Real.log 7) * R * Real.log R ≤ n := by
  obtain ⟨_,ha,hb⟩ := appendix_J46 he hr hh
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hR : (16:ℝ) ≤ R := by exact_mod_cast hr.1
  have hu : (R:ℝ)/Real.log 7 * (ε/2 * Real.log R) ≤ 16*n+1 :=
    (mul_le_mul_of_nonneg_left ((ha.trans hb).trans (le_max_left _ _)) (by positivity)).trans hk
  rw [div_mul_eq_mul_div,div_le_iff₀ h7] at hu
  have hl : Real.log 7 ≤ ε / 2 * Real.log R :=
    (Real.log_le_log (by norm_num) (by norm_num : (7:ℝ) ≤ 64)).trans hr.2
  have ht : 4*Real.log 7 ≤ ε*R*Real.log R := by
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_right hR h7.le,h7]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hu,ht]

theorem fixed_prices {γ w L : ℝ} (hw : 0 < w)
    (hl : L = Real.log (1/(1/8:ℝ)))
    (hp : γ/2 ≤ w*L ∧ w*L ≤ 2*γ) :
    γ/6 ≤ w ∧ w ≤ γ := by
  rw [show (1:ℝ)/(1/8)=2^3 by norm_num,Real.log_pow] at hl
  push_cast at hl
  have ha : 2 ≤ L := by linarith [two_thirds_lt_log_two]
  have hb : L ≤ 3 := by linarith [Real.log_two_lt_d9]
  constructor <;> nlinarith [hp.1,hp.2]

end
end PaperMath.RankLesson
