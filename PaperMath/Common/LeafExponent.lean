module

public import PaperMath.Common.ObservationJensen

/-! H.24. The exponential bound uses the individual coordinate counts
of a single stopped leaf. They need not be independent or identically
distributed. -/
@[expose] public section
namespace PaperMath.Advice
noncomputable section
open Observation
open scoped Classical
variable {ι : Type*} [Fintype ι]

def residual (R t : ℝ) := R/2 * Real.exp (-(Real.log 7) * (t/R))
def envelope (R t : ℝ) := Real.exp (-residual R t)

theorem point (n : ℕ) :
    (1 + (1/7:ℝ)^n)⁻¹ ≤ 1 - (1/7:ℝ)^n / 2 := by
  have h : (1/7:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [show 0 ≤ (1/7:ℝ)^n by positivity]

theorem first_factor (N : ι → ℕ) :
    (∏ i, (1 + (1/7:ℝ)^N i))⁻¹ ≤ ∏ i, (1 - (1/7:ℝ)^N i / 2) := by
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => point (N i)

theorem second_factor (N : ι → ℕ) :
    (∏ i, (1 - (1/7:ℝ)^N i / 2)) ≤ Real.exp (-(∑ i, (1/7:ℝ)^N i)/2) := by
  rw [← Finset.sum_neg_distrib,Finset.sum_div,Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    have h : (1/7:ℝ)^N i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · intro i _
    linarith only [Real.add_one_le_exp (-((1/7:ℝ)^N i)/2)]

theorem third_factor (N : ι → ℕ) {t : ℝ} (hr : 0 < (Fintype.card ι:ℝ))
    (hn : (∑ i, (N i:ℝ)) ≤ t) :
    residual (Fintype.card ι) t ≤ (∑ i, (1/7:ℝ)^N i)/2 := by
  let R : ℝ := Fintype.card ι
  let a := Real.log 7 * (t/R)
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => exponential_support a (N i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum] at h
  have e : R * a = Real.log 7 * t := by
    unfold a
    have hR : 0 < R := hr
    field_simp
  have ht : R ≤ Real.exp a * ∑ i, (1/7:ℝ)^N i := by
    change R * (a + 1) - _ ≤ _ at h
    linarith only [h,e,mul_le_mul_of_nonneg_left hn h7.le]
  rw [residual,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  change R / 2 ≤ _ * Real.exp a
  linarith only [ht]

theorem appendix_H24 (N : ι → ℕ) {t : ℝ} (hr : 0 < (Fintype.card ι:ℝ))
    (hn : (∑ i, (N i:ℝ)) ≤ t) :
    (∏ i, (1 + (1/7:ℝ)^N i))⁻¹ ≤ envelope (Fintype.card ι) t := by
  refine (first_factor N).trans ((second_factor N).trans (Real.exp_le_exp.mpr ?_))
  rw [neg_div]
  exact neg_le_neg (third_factor N hr hn)

end
end PaperMath.Advice
