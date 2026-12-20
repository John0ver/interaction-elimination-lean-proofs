module

public import PaperMath.Appendix.J5
public import PaperMath.Common.AdviceGrowth

/-! Why the complete-knowledge formula cannot simply be added to
a partial record. The actual rank of the BCH examples is eventually
at most r^(3/4), and the ratio beats each fixed constant. -/
@[expose] public section
namespace PaperMath.BCH.Code
noncomputable section
open Filter Acquisition Fees RankLesson
open scoped Classical
variable {r : ℕ} (C : Code r)

theorem polynomial_bound (hr : 16 ≤ r) (hs : Thin r 0) :
    (C.H.rank:ℝ) ≤ (r:ℝ)^(1-(1:ℝ)/4) ∧
    geometricF (rowSpace C.H) ≤ geometricG (rowSpace C.H) ∧
    geometricG (rowSpace C.H) ≤ 4*residualScale r := by
  have h1 : 1 ≤ r := by omega
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr h1
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hl := Real.log_pos (by linarith : (1:ℝ)<r+1)
  obtain ⟨_,ha,hb⟩ := C.single_geometry h1
  refine ⟨?_,ha,hb.trans (C.cost h1)⟩
  rw [C.rank]
  apply le_trans (le_trans (le_add_of_nonneg_right (by positivity)) (C.cost h1))
  have hk : 16 * Real.logb 2 ((r:ℝ)+1) ≤ Real.sqrt r := by
    unfold Thin at hs
    rw [Real.logb,← mul_div_assoc,div_le_iff₀ h2]
    linarith only [hs,hl,mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le (Real.sqrt_nonneg (r:ℝ))]
  have hnn : 0 ≤ Real.logb 2 ((r:ℝ)+1) := div_nonneg hl.le h2.le
  have hp : ((r:ℝ)^(1-(1:ℝ)/4))^2 = r * Real.sqrt r := by
    rw [← Real.rpow_mul_natCast hr'.le,show (1-(1:ℝ)/4)*((2:ℕ):ℝ) = 1+1/2 by norm_num,
      Real.rpow_add hr',Real.rpow_one,Real.sqrt_eq_rpow]
  have hle : (4*residualScale r)^2 ≤ ((r:ℝ)^(1-(1:ℝ)/4))^2 := by
    rw [hp,mul_pow,residualScale,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hk hr'.le]
  exact le_of_sq_le_sq hle (by positivity)

theorem rank_eventually : ∀ᶠ r : ℕ in atTop, ∀ C : Code r,
    (C.H.rank:ℝ) ≤ (r:ℝ)^(1-(1:ℝ)/4) ∧ geometricF (rowSpace C.H) ≤ geometricG (rowSpace C.H) ∧
    geometricG (rowSpace C.H) ≤ 4*residualScale r := by
  filter_upwards [eventually_ge_atTop 16,thin_eventually 0] with r hr hs
  exact fun C => C.polynomial_bound hr hs

theorem extra_term (L : ℝ) (hl : 0 < L) :
    geometricG (rowSpace C.H) + r * Real.log (L+1) / L ≤ 2*r := by
  have hg : geometricG (rowSpace C.H) ≤ r := by
    simpa only [Fintype.card_fin] using geometricG_le_card (rowSpace C.H)
  have hu : Real.log (L+1) ≤ L := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < L+1)]
  have h : r * Real.log (L+1) / L ≤ r :=
    (div_le_iff₀ hl).mpr (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  linarith

theorem obstruction (D : ℝ) (hd : 0 < D) :
    ∀ᶠ r : ℕ in atTop, ∀ (C : Code r) (W : Workflow (Fin r) (Fin C.h) 1),
      W.M = C.H → W.δ = 1/8 → W.Matched →
      ∀ S : Classes (Fin r), W.Presented S →
      majorityProfile W.stage W.p W.δ W.w ∈ S.linear →
        D * W.γ * (W.psi + r * Real.log (W.L+1) / W.L) < S.ad := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [rank_eventually,eventually_large (by norm_num : (0:ℝ)<1/4),
    h.eventually (eventually_gt_atTop (3072 * Real.log 7 * D))] with r hb hr hl
  intro C W hM hw hp S hs hm
  have hh : (W.M.rank:ℝ) ≤ (r:ℝ)^(1-(1:ℝ)/4) := hM.symm ▸ (hb C).1
  have ha := (Workflow.appendix_J45 (by norm_num) hr hh hw hp S hs hm).1
  have he : 0 < W.L := lt_of_lt_of_le (by norm_num) (log_eight W.δpos hw.le)
  have hg := W.γpos
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by have := hr.1; omega)
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  change 3072 * Real.log 7 * D < Real.log r at hl
  rw [Workflow.psi,OneBlock.psi,hM]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (C.extra_term W.L he) (mul_pos hd hg).le)
  apply lt_of_lt_of_le _ ha
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hl (mul_pos hg hr')]

end
end PaperMath.BCH.Code
