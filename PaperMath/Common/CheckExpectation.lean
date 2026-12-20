module

public import PaperMath.Common.CheckVolume

/-! J.10–J.12. Under independent uniform binary rows, compute the kernel probability of each nonzero word and bound the mean number of short nonzero kernel words by one half. -/
@[expose] public section
namespace PaperMath.Correction.RandomRows
noncomputable section
open scoped Classical
open ResidualChecks FiniteProductLaw
variable {ι : Type*} [Fintype ι] {R k t b : ℕ}

abbrev allRows (ι : Type*) : Submodule (ZMod 2) (ι → ZMod 2) := ⊤

def drawn (v : Fin b → allRows ι) : Matrix (Fin b) ι (ZMod 2) :=
  fun j => (v j).val

def kept (k : ℕ) (v : Fin b → allRows ι) :=
  (shortResidualWords (allRows ι) k).filter (fun y => (drawn v).mulVec y = 0)

theorem nonorthogonal {y : ι → ZMod 2} (hy : y ≠ 0) :
    y ∉ orthogonal (allRows ι) := by
  rw [allRows,← orthogonal_bot,orthogonal_orthogonal]
  exact hy

theorem short_iff (y : ι → ZMod 2) :
    y ∈ shortResidualWords (allRows ι) k ↔ y ≠ 0 ∧ (binarySupport y).card ≤ k := by
  constructor
  · intro h
    exact ⟨by intro he; subst y; exact zero_not_shortResidualWords _ _ h,
      (Finset.mem_filter.mp h).2.2.2⟩
  rintro ⟨hy,hk⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonorthogonal hy,?_,hk⟩
  apply Finset.card_pos.mpr
  by_contra hn
  exact hy (binarySupport_injective (by
    simpa [binarySupport] using Finset.not_nonempty_iff_eq_empty.mp hn))

theorem random_kernel (b : ℕ) {y : ι → ZMod 2} (hy : y ≠ 0) :
    expect (uniformRowWeight (allRows ι)) (fun v : Fin b → allRows ι =>
      if (drawn v).mulVec y = 0 then 1 else 0) = (1/2:ℝ)^b := by
  let f := fun u : allRows ι => if dotProduct u.val y = 0 then (1:ℝ) else 0
  have he (v : Fin b → allRows ι) :
      (if (drawn v).mulVec y = 0 then (1:ℝ) else 0) = ∏ j, f (v j) := by
    by_cases hv : (drawn v).mulVec y = 0
    · have hh (j) : dotProduct (v j).val y = 0 := congrFun hv j
      simp [hv,f,hh]
    have hh : ∃ j, dotProduct (v j).val y ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨j,hj⟩ := hh
    rw [ite_eq_right hv,Finset.prod_eq_zero (Finset.mem_univ j) (show f (v j) = 0 by
      simp [f,hj])]
  simp_rw [he]
  rw [expect_product]
  exact congrArg (· ^ b) (uniform_row_survival_half _ y (nonorthogonal hy))

theorem expected_kept (b k : ℕ) :
    expect (uniformRowWeight (allRows ι)) (fun v : Fin b → allRows ι =>
      ((kept k v).card : ℝ)) =
      (shortResidualWords (allRows ι) k).card * (1/2:ℝ)^b := by
  let S := shortResidualWords (allRows ι) k
  let p := uniformRowWeight (allRows ι)
  have h (v : Fin b → allRows ι) : ((kept k v).card : ℝ) =
      ∑ y ∈ S, if (drawn v).mulVec y = 0 then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [h]
  calc
    _ = ∑ y ∈ S, expect p (fun v : Fin b → allRows ι =>
          if (drawn v).mulVec y = 0 then 1 else 0) := by
      simp only [expect,p,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ _ ∈ S, (1/2:ℝ)^b := Finset.sum_congr rfl fun y hy =>
      random_kernel b ((short_iff y).mp hy).1
    _ = _ := by simp [S]

theorem volume_half (hk : 1 ≤ k) (hr : 1 ≤ R) :
    (volume R k:ℝ) * (1/2:ℝ)^checkBits R k ≤ 1/2 := by
  have hv : 0 < (volume R k:ℝ) := Nat.cast_pos.mpr (volume_pos hk hr)
  have hl := Nat.le_ceil (Real.logb 2 (volume R k:ℝ))
  rw [Real.logb_le_iff_le_rpow (by norm_num) hv,Real.rpow_natCast] at hl
  rw [checkBits,pow_succ,← mul_assoc,one_div,inv_pow,← div_eq_mul_inv]
  exact mul_le_of_le_one_left (by norm_num) ((div_le_one (by positivity)).mpr hl)

theorem expected_half (hk : 1 ≤ k) (hr : 1 ≤ Fintype.card ι) :
    expect (uniformRowWeight (allRows ι)) (fun v : Fin (checkBits (Fintype.card ι) k) → allRows ι =>
      ((kept k v).card:ℝ)) ≤ 1/2 := by
  rw [expected_kept]
  apply le_trans _ (volume_half hk hr)
  have hh := shortResidualWords_card_add_one_le_choose (allRows ι) k
  rw [← volume_add] at hh
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_succ_le_succ hh)) (by positivity)

end
end PaperMath.Correction.RandomRows
