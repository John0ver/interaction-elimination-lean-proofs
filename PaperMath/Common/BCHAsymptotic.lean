module

public import PaperMath.Common.BCHPrices
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The sublinear confidence and actual-rank limits are uniform over
the number of blocks and the choice of independent BCH rows. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open Filter Topology
open scoped Classical

theorem log_limit : Tendsto (fun r : ℕ => Real.log ((r:ℝ)+1) / Real.sqrt r)
    atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  simp only [Function.comp_def,← Real.sqrt_eq_rpow,mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun r =>
    div_nonneg (Real.log_nonneg (by simp)) (Real.sqrt_nonneg _)) ?_ h
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have ht : (r:ℝ)+1 ≤ (r:ℝ)^2 := by nlinarith
  have hb := Real.log_le_log (by positivity) ht
  rw [Real.log_pow,Nat.cast_ofNat] at hb
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)

theorem scale_eq {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    scale m r / ((m*r:ℕ):ℝ) = Real.log ((r:ℝ)+1) / Real.sqrt r := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [scale,Nat.cast_mul]
  field_simp
  ring_nf
  simp [Real.sq_sqrt hr'.le]

theorem confidence_ratio {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    32 * (Real.log ((r:ℝ)+1)/Real.sqrt r) ≤ L m r / ((m*r:ℕ):ℝ) ∧
    L m r / ((m*r:ℕ):ℝ) ≤ 128 * (Real.log ((r:ℝ)+1)/Real.sqrt r) := by
  rw [← scale_eq hm hr,← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (appendix_F42 m hr).1 (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (appendix_F42 m hr).2 (Nat.cast_nonneg _)⟩

theorem sublinear_confidence (m : ℕ → ℕ) (hm : ∀ r, 1 ≤ m r) :
    Tendsto (fun r => L (m r) r / ((m r * r:ℕ):ℝ)) atTop (𝓝 0) := by
  have hu := log_limit.const_mul 128
  rw [mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact div_nonneg ((mul_nonneg (by norm_num) (scale_nonneg _ _)).trans
      (appendix_F42 _ hr).1) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact (confidence_ratio (hm r) hr).2

theorem normalized_scale {r : ℕ} (hr : 1 ≤ r) :
    residualScale r / r = Real.sqrt (Real.logb 2 ((r:ℝ)+1) / r) := by
  have h0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h1 : 0 ≤ Real.logb 2 ((r:ℝ)+1) := Real.logb_nonneg (by norm_num) (by simp)
  rw [residualScale,Real.sqrt_mul h0.le,Real.sqrt_div h1]
  rw [mul_comm (Real.sqrt r),mul_div_assoc,Real.sqrt_div_self,div_eq_mul_inv]

theorem sublinear_scale : Tendsto (fun r : ℕ => residualScale r / r) atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := ((log_limit.mul ht).div_const (Real.log 2)).sqrt
  simp only [Function.comp_def,zero_mul,zero_div,Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [normalized_scale hr,Real.logb]
  congr 1
  rw [div_eq_mul_inv (Real.log ((r:ℝ)+1)) (Real.sqrt r),mul_assoc,← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

theorem sublinear_rank (C : ∀ r, Code r) :
    Tendsto (fun r => ((C r).h:ℝ)/r) atTop (𝓝 0) := by
  have h := sublinear_scale.const_mul 4
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 256] with r hr
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((C r).appendix_F32 hr).1 (Nat.cast_nonneg _)

def separation (r : ℕ) := Real.sqrt ((r:ℝ) / Real.logb 2 ((r:ℝ)+1))

theorem separation_eq {r : ℕ} (hr : 1 ≤ r) :
    separation r = (residualScale r / r)⁻¹ := by
  rw [separation,normalized_scale hr,← Real.sqrt_inv,inv_div]

theorem separation_grows : Tendsto separation atTop atTop := by
  have ht : Tendsto (fun r : ℕ => residualScale r / r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨sublinear_scale,?_⟩
    filter_upwards [eventually_ge_atTop 1] with r hr
    change 0 < residualScale r / (r:ℝ)
    have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    have hl := zero_lt_one.trans_le (one_le_logb_two_succ hr)
    unfold residualScale
    positivity
  apply (tendsto_inv_nhdsGT_zero.comp ht).congr'
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (separation_eq hr).symm

end
end PaperMath.BCH
