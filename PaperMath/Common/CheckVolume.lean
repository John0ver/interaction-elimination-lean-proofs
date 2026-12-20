module

public import PaperMath.Common.CorrectionCell
public import PaperMath.Common.ResidualRationalCertificate
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! J.12 and the random-check existence argument. The zero word is
excluded from the union bound. Replacing the rows by an independent
basis does not increase the number of taught bits. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open scoped Classical
open ResidualChecks
variable {R k t : ℕ}

def volume (R k : ℕ) := (∑ i ∈ Finset.range (k+1), R.choose i) - 1
def checkBits (R k : ℕ) := ⌈Real.logb 2 (volume R k : ℝ)⌉₊ + 1

theorem volume_add (R k : ℕ) :
    volume R k + 1 = ∑ i ∈ Finset.range (k+1), R.choose i := by
  apply Nat.sub_add_cancel
  exact (Nat.choose_zero_right R).symm.le.trans
    (Finset.single_le_sum (f := R.choose) (fun _ _ => Nat.zero_le _) (by simp))

theorem volume_pos (hk : 1 ≤ k) (hr : 1 ≤ R) : 0 < volume R k := by
  have h := Finset.sum_le_sum_of_subset (f := R.choose)
    (Finset.range_mono (show 2 ≤ k+1 by omega))
  rw [← volume_add R k] at h
  simp [Finset.sum_range_succ] at h
  omega

theorem appendix_J12 (hk : 1 ≤ k) (hr : k ≤ R) :
    ((∑ i ∈ Finset.range (k+1), R.choose i : ℕ):ℝ) ≤
      (Real.exp 1 * R / (k:ℝ))^k := by
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hr0 : (0:ℝ) < R := Nat.cast_pos.mpr (hk.trans hr)
  let z : ℝ := k / (R:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have hz1 : z ≤ 1 := (div_le_one hr0).mpr (by exact_mod_cast hr)
  apply le_of_mul_le_mul_left _ (pow_pos hz k)
  rw [← mul_pow,show z * (Real.exp 1 * R / (k:ℝ)) = Real.exp 1 by unfold z; field_simp]
  push_cast
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), z^i * (R.choose i:ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz.le hz1
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ Finset.range (R+1), z^i * (R.choose i:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (by intros; positivity)
    _ = (z+1)^R := by simp [add_pow]
    _ ≤ (Real.exp z)^R := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp z) R
    _ = (Real.exp 1)^k := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,show (R:ℝ)*z = k*1 by unfold z; field_simp]

theorem volume_lt (hk : 1 ≤ k) (hr : 1 ≤ R) : volume R k < 2 ^ checkBits R k := by
  have hpos : 0 < (volume R k:ℝ) := Nat.cast_pos.mpr (volume_pos hk hr)
  have h : Real.logb 2 (volume R k) < (checkBits R k:ℝ) := by
    rw [checkBits,Nat.cast_add,Nat.cast_one]
    linarith [Nat.le_ceil (Real.logb 2 (volume R k:ℝ))]
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos,Real.rpow_natCast] at h
  exact_mod_cast h

theorem bits_bound (hk : 1 ≤ k) (hr : k ≤ R) :
    (checkBits R k:ℝ) ≤ k * Real.logb 2 (Real.exp 1 * R / (k:ℝ)) + 2 := by
  have h1 : (1:ℝ) ≤ volume R k := by exact_mod_cast volume_pos hk (hk.trans hr)
  have h2 := appendix_J12 hk hr
  rw [← volume_add,Nat.cast_add,Nat.cast_one] at h2
  have hl := Real.log_le_log (by linarith : (0:ℝ) < volume R k)
    (le_trans (by linarith) h2)
  rw [Real.log_pow] at hl
  have hn : 0 ≤ Real.logb 2 (volume R k) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num))
  have hh := Nat.ceil_lt_add_one hn
  rw [checkBits,Nat.cast_add,Nat.cast_one]
  apply (add_le_add_left hh.le _).trans
  rw [Real.logb,Real.logb,← mul_div_assoc]
  linarith only [div_le_div_of_nonneg_right hl (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem checks_exist (ι : Type*) [Fintype ι] (ht : 1 ≤ t) (hr : 1 ≤ Fintype.card ι) :
    ∃ h ≤ checkBits (Fintype.card ι) (2*t), ∃ H : Matrix (Fin h) ι (ZMod 2),
      H.rank = h ∧ Separated H t := by
  let W : Submodule (ZMod 2) (ι → ZMod 2) := ⊤
  let S := shortResidualWords W (2*t)
  have hcard : S.card < 2 ^ checkBits (Fintype.card ι) (2*t) := by
    have hs := shortResidualWords_card_add_one_le_choose W (2*t)
    rw [← volume_add] at hs
    exact lt_of_le_of_lt (Nat.le_of_succ_le_succ hs) (volume_lt (by omega) hr)
  obtain ⟨V,_,hv,hkill⟩ := exists_subspace_avoiding W S
    (fun _ hy => (Finset.mem_filter.mp hy).2.1) _ hcard
  obtain ⟨H,_,he,hh⟩ := exists_independent_row_matrix V
  refine ⟨_,hv,H,hh,?_⟩
  intro y hy hy0
  have hyV : y ∈ orthogonal V := by rw [← he,orthogonal_rowSpace]; exact hy0
  have hyW : y ∉ orthogonal W := by
    rw [show W = ⊤ from rfl,← orthogonal_bot,orthogonal_orthogonal]
    exact hy
  have hpos : 1 ≤ (binarySupport y).card := by
    apply Finset.card_pos.mpr
    by_contra hn
    have hzero : binarySupport y = binarySupport (0 : ι → ZMod 2) := by
      simpa [binarySupport] using Finset.not_nonempty_iff_eq_empty.mp hn
    exact hy (binarySupport_injective hzero)
  by_contra hn
  exact hkill y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyW,hpos,by omega⟩) hyV

end
end PaperMath.Correction
