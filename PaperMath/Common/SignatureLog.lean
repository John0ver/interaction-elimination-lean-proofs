module

public import PaperMath.Common.SignatureCounting

/-! B.4. The binomial estimate is proved by retaining a single term of
(1+t)^n, with t = k/n, and using log(1+t) ≤ t. -/
@[expose] public section
namespace PaperMath.SignatureCounting
noncomputable section

theorem log_choose_le {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    Real.log (n.choose k) ≤ k * (1 + Real.log ((n:ℝ)/k)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hkn
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  let t := (k:ℝ)/n
  have ht : 0 < t := div_pos hk' hn
  have h : t ^ k * (n.choose k : ℝ) ≤ (t + 1)^n := by
    rw [add_pow]
    simpa only [one_pow,mul_one] using Finset.single_le_sum
      (f := fun i : ℕ => t^i * (1:ℝ)^(n-i) * n.choose i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hc.ne',Real.log_pow,Real.log_pow] at hl
  have hlog : Real.log ((n:ℝ)/k) = -Real.log t := by
    rw [show (n:ℝ)/k = t⁻¹ by simp [t],Real.log_inv]
  have hlt := Real.log_le_sub_one_of_pos (by positivity : 0 < t+1)
  have ht' : (n:ℝ) * t = k := by unfold t; field_simp
  rw [hlog]
  linarith only [hl,mul_le_mul_of_nonneg_left hlt hn.le,ht']

theorem log_countBound {ℓ : ℕ} (m : ℕ) (hℓ : 0 < ℓ) :
    Real.log (countBound ℓ m) ≤ ((ℓ:ℝ)+1) * Real.log 2 +
      ℓ * (1 + Real.log (1 + (m:ℝ)/ℓ)) := by
  have hc : 0 < ((ℓ + m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ ℓ + m)
  have hp : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ
  unfold countBound
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) hc.ne',Real.log_pow,
    Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,← Nat.choose_symm_add]
  have h := log_choose_le hℓ (by omega : ℓ ≤ ℓ+m)
  rw [Nat.cast_add,add_div,div_self hp.ne'] at h
  exact add_le_add_right h _

theorem appendix_B4 {ℓ : ℕ} (m : ℕ) (hℓ : 0 < ℓ) :
    Real.logb 2 (countBound ℓ m) ≤ 3 * (ℓ * (1 + Real.log (1 + (m:ℝ)/ℓ)) + 1) := by
  have hlog : 0 ≤ Real.log (1 + (m:ℝ)/ℓ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hℓ' : 0 ≤ (ℓ:ℝ) := Nat.cast_nonneg _
  have hp := mul_nonneg hℓ' hlog
  rw [Real.logb,div_le_iff₀ (by linarith : 0 < Real.log 2)]
  have h4 := mul_le_mul_of_nonneg_left h2.le
    (show 0 ≤ 3 * (ℓ * (1 + Real.log (1 + (m:ℝ)/ℓ)) + 1) - ((ℓ:ℝ)+1) by nlinarith)
  linarith only [h4,log_countBound m hℓ,hp]

end
end PaperMath.SignatureCounting
