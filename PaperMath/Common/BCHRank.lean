module

public import PaperMath.Common.BCHSpace

/-! F.32 and F.38–40, retaining the rank of the independent rows
actually selected, including the boundary r = 256. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open scoped Classical
variable {r h : ℕ}

theorem appendix_F39 (hr : 256 ≤ r) :
    (ell r : ℝ) ≤ Real.logb 2 (r:ℝ) + 2 ∧
    Real.logb 2 (r:ℝ) + 2 ≤ (r:ℝ)/16 := by
  have hr' : (256:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r:ℝ) := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have h := Real.log_le_log (by positivity : 0 < (r:ℝ)+1)
      (by linarith : (r:ℝ)+1 ≤ 2*r)
    rw [Real.log_mul (by norm_num) hp.ne'] at h
    have hu : Real.logb 2 ((r:ℝ)+1) ≤ Real.logb 2 (r:ℝ) + 1 := by
      unfold Real.logb
      field_simp
      linarith
    have ht := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 ((r:ℝ)+1) from
      zero_le_one.trans (one_le_logb_two_succ (by omega)))
    rw [ell_eq]
    linarith
  · have h256 : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256:ℝ) = 2^(8:ℕ) by norm_num,Real.log_pow]
      norm_num
    have ht := Real.log_le_sub_one_of_pos (show 0 < (r:ℝ)/256 by positivity)
    rw [Real.log_div hp.ne' (by norm_num),h256] at ht
    rw [Real.logb,← le_sub_iff_add_le,div_le_iff₀ h2]
    linarith only [ht, hr',mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
      (show 0 ≤ (r:ℝ)/16 - 10 by linarith)]

theorem appendix_F40 (hr : 256 ≤ r) :
    ((checks r * ell r : ℕ):ℝ) ≤ Real.sqrt ((r:ℝ) * ell r) + ell r ∧
    Real.sqrt ((r:ℝ) * ell r) + ell r ≤ 5 * r / 16 ∧ 5 * (r:ℝ) / 16 < (r:ℝ)/2 := by
  have hr' : (256:ℝ) ≤ r := by exact_mod_cast hr
  have h := appendix_F39 hr
  have he := h.1.trans h.2
  have ep : 0 < (ell r:ℝ) := by exact_mod_cast ell_pos (show 1 ≤ r by omega)
  have hr0 : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have hs : Real.sqrt ((r:ℝ)*ell r) ≤ r/4 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left he hr0]⟩
  have hm : Real.sqrt ((r:ℝ)/ell r) * ell r = Real.sqrt ((r:ℝ)*ell r) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  have ht : (checks r : ℝ) ≤ Real.sqrt ((r:ℝ)/ell r) + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  rw [Nat.cast_mul]
  exact ⟨by linarith only [hm,mul_le_mul_of_nonneg_right ht ep.le],
    by linarith only [he,hs], by linarith⟩

structure Code (r : ℕ) where
  h : ℕ
  H : Matrix (Fin h) (Fin r) (ZMod 2)
  independent : LinearIndependent (ZMod 2) H.row
  space : CheckSpace r (rowSpace H)

theorem code_exists (r : ℕ) : Nonempty (Code r) := by
  obtain ⟨S,hs⟩ := check_space r
  obtain ⟨H,hi,hrow,_⟩ := exists_independent_row_matrix S
  exact ⟨⟨_,H,hi,by rw [hrow]; exact hs⟩⟩

namespace Code
variable (C : Code r)

theorem rank : C.H.rank = C.h := by
  rw [C.independent.rank_matrix,Fintype.card_fin]

theorem dim : Module.finrank (ZMod 2) (rowSpace C.H) = C.h := by
  exact C.H.rank_eq_finrank_span_row.symm.trans C.rank

theorem size : C.h ≤ checks r * ell r := C.dim ▸ C.space.1

theorem appendix_F38 (hr : 1 ≤ r) :
    C.h ≤ checks r * ell r ∧
    (∀ x ∈ LinearMap.ker C.H.mulVecLin, x ≠ 0 → distance r ≤ (binarySupport x).card) ∧
    ((C.h:ℝ) + (r:ℝ) / distance r ≤ (5/2:ℝ) * Real.sqrt ((r:ℝ)*ell r)) ∧
    (5/2:ℝ) * Real.sqrt ((r:ℝ)*ell r) < 4 * residualScale r := by
  rw [← orthogonal_rowSpace]
  exact ⟨C.size,C.space.2.1,(add_le_add (Nat.cast_le.mpr C.size) le_rfl).trans
    (checks_cost hr).1,(checks_cost hr).2⟩

theorem cost (hr : 1 ≤ r) : (C.h:ℝ) + (r:ℝ)/distance r ≤ 4 * residualScale r :=
  (C.appendix_F38 hr).2.2.1.trans (C.appendix_F38 hr).2.2.2.le

theorem appendix_F32 (hr : 256 ≤ r) :
    (C.h:ℝ) ≤ 4 * residualScale r ∧ 2 * C.h < r := by
  obtain ⟨ha,hb,hc⟩ := appendix_F40 hr
  have hl : (C.h:ℝ) ≤ ((checks r * ell r : ℕ):ℝ) := by exact_mod_cast C.size
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans (C.cost (by omega)),?_⟩
  exact_mod_cast (by linarith only [ha,hb,hc,hl] : 2*(C.h:ℝ) < r)

end Code
end
end PaperMath.BCH
