module

public import PaperMath.Common.SignatureLog
public import PaperMath.Common.ObservationJensen

/-! B.19–B.28. Quantitative estimates for the low-fee case. The logarithm
estimate is obtained from a supporting line at 513 and does not depend on
the number of coordinates or on the rank deficiency. -/
@[expose] public section
namespace PaperMath.Interactive
noncomputable section
open SignatureCounting

def cutoff (k : ℝ) : ℕ := ⌈16 * k⌉₊

def threshold (M : ℕ) : ℝ := (32 * (M:ℝ))⁻¹

def height (η δ : ℝ) : ℝ := Real.log (η^2/δ) / Real.log 7

theorem threshold_pos {M : ℕ} (hM : 0 < M) : 0 < threshold M := by
  unfold threshold
  positivity

theorem threshold_eq {M : ℕ} (hM : 0 < M) : M * threshold M = (1:ℝ) / 32 := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  unfold threshold
  field_simp

theorem cutoff_bounds {k : ℝ} (hk : 1/16 < k) :
    0 < cutoff k ∧ 16 * k ≤ (cutoff k : ℝ) ∧ (cutoff k : ℝ) < 16 * k + 1 := by
  have hh : 0 < 16 * k := by linarith
  have hl := Nat.le_ceil (16 * k)
  exact ⟨by exact_mod_cast hh.trans_le hl, hl, Nat.ceil_lt_add_one hh.le⟩

theorem paid_tail {k : ℝ} (hk : 1/16 < k) : k / ((cutoff k : ℝ) + 1) ≤ 1/16 := by
  rw [div_le_iff₀ (by positivity)]
  linarith [(cutoff_bounds hk).2.1]

theorem appendix_B25 {k Φ : ℝ} (hk : 1/16 < k) (hlo : k < Φ / 16384) :
    1024 < Φ ∧ (cutoff k:ℝ) < Φ / 512 := by
  have h := (cutoff_bounds hk).2.2
  constructor <;> linarith

theorem log_513_lt : Real.log 513 < 7 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<513)
    (by norm_num : (513:ℝ) ≤ 2^(10:ℕ))
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

theorem log_support {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    x * (1 + Real.log (1 + y/x)) ≤ 7*x + (x+y)/513 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+y/x)/513)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have h1 : 1 + Real.log (1 + y/x) ≤ 7 + (1+y/x)/513 := by linarith [log_513_lt]
  apply (mul_le_mul_of_nonneg_left h1 hx.le).trans
  exact le_of_eq (by field_simp)

theorem appendix_B26 {ℓ m : ℕ} {Φ : ℝ} (hℓ : 0 < ℓ) (he : (ℓ:ℝ) < Φ/512)
    (hm : (m:ℝ) ≤ Φ) (hΦ : 1024 < Φ) :
    Real.log (countBound ℓ m) < Φ/50 := by
  have hℓp : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ
  have h7 : Real.log 2 < 7/10 := by linarith [Real.log_two_lt_d9]
  have h := mul_lt_mul_of_pos_left h7 (by positivity : 0 < (ℓ:ℝ)+1)
  linarith only [log_countBound m hℓ, log_support hℓp (Nat.cast_nonneg m), h,he,hm,hΦ]

theorem appendix_B27 {M : ℕ} {Φ L : ℝ}
    (hM : Real.log M < Φ/50) (hΦ : 1024 < Φ) (hL : Φ/2 < L) :
    2 * Real.log 32 + 2 * Real.log M < 7 + Φ/25 ∧ 7 + Φ/25 < Φ/20 ∧
    Φ/20 < L/10 ∧ L/10 < L/2 := by
  have h32 : Real.log 32 < 7/2 := by
    rw [show (32:ℝ) = 2^5 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem appendix_B28 {M : ℕ} {δ : ℝ} (hM : 0 < M) (hd : 0 < δ)
    (h : 2 * Real.log 32 + 2 * Real.log M < Real.log (1/δ)/2) :
    height (threshold M) δ = (Real.log (1/δ) - 2 * Real.log 32 - 2 * Real.log M) / Real.log 7 ∧
    Real.log (1/δ) / (2 * Real.log 7) < height (threshold M) δ := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  have he : Real.log ((threshold M)^2/δ) =
      Real.log (1/δ) - 2 * Real.log 32 - 2 * Real.log M := by
    unfold threshold
    rw [Real.log_div (by positivity) hd.ne',Real.log_pow,Real.log_inv,
      Real.log_mul (by norm_num) hp.ne',one_div,Real.log_inv]
    norm_num
    ring
  rw [height,he]
  refine ⟨rfl,?_⟩
  rw [div_lt_div_iff₀ (by positivity) h7]
  linarith only [mul_lt_mul_of_pos_right h h7]

end
end PaperMath.Interactive
