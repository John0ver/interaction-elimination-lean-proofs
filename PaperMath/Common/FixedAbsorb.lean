module

public import PaperMath.Common.LinearCharges
public import PaperMath.Appendix.D2

/-! F.29–F.30 without the main confidence regime. Bound the proposal
term by the separate acquisition assumption and use T ≥ 1 for fallback. -/
@[expose] public section
namespace PaperMath.FixedLesson
noncomputable section
open LinearStageExecution
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {T P w γ L B N : ℝ}

def constant : ℝ := 4 + 138 * 2^34

theorem constant_pos : 0 < constant := by norm_num [constant]

theorem appendix_F30 (hw : 0 ≤ w) (hp : w * L ≤ 2*γ) (hT : 1 ≤ T)
    (hP : P ≤ 64 * L * T) :
    w * P ≤ 128 * γ * T := by
  have ht : 0 ≤ T := by linarith
  linarith only [mul_le_mul_of_nonneg_left hP hw,mul_le_mul_of_nonneg_right hp ht]

theorem absorb {R : ℕ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hg : 0 ≤ γ) (hp : w * L ≤ 2*γ) (hT : 1 ≤ T)
    (hb : 0 ≤ B) (hn : 0 ≤ N) (hbn : B + N ≤ 4 * T) (hP : P ≤ 64 * L * T) :
    γ * B + w * ((2^34:ℝ) * (L * N + P + L/(R:ℝ)^2)) ≤ constant * γ * T := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR2 : 1 ≤ (R:ℝ)^2 := one_le_pow₀ hr
  have hB := mul_le_mul_of_nonneg_left (show B ≤ 4*T by linarith) hg
  have hN := mul_le_mul_of_nonneg_left (show N ≤ 4*T by linarith) hg
  have hs := mul_le_mul_of_nonneg_right hp hn
  have hc : w * (L/(R:ℝ)^2) ≤ 2*γ*T := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hp (sq_nonneg _)).trans
      ((div_le_self (by positivity) hR2).trans (le_mul_of_one_le_right (by positivity) hT))
  unfold constant
  linarith only [hB,hN,hs,hc,appendix_F30 hw hp hT hP]

theorem scheme_upper {M : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m}
    {V : Spaces stage} {δ : ℝ} (D : Plan M stage δ V) (hR : 1 ≤ Fintype.card ι)
    (hw : 0 ≤ w) (hg : 0 ≤ γ) (hp : w * Real.log (1/δ) ≤ 2*γ) (hT : 1 ≤ T)
    (hV : (∑ j, linearObjective (V j)) ≤ 4*T)
    (hP : RankSums.P (stageWidth stage) ≤ 64 * Real.log (1/δ) * T) (x : ι → ZMod 2) :
    D.meanFee w γ x ≤ constant * γ * T := by
  exact (D.appendix_F29 hR hw γ x).trans (absorb hR hw hg hp hT
    (size_nonneg V) (mass_nonneg V) ((cost_split V).le.trans hV) hP)

end
end PaperMath.FixedLesson
