module

public import PaperMath.Common.CheckExpectation

/-! J.10–J.14. Extract a matrix with no short nonzero kernel words from its mean, and a basis matrix with exactly the same kernel. -/
@[expose] public section
namespace PaperMath.Correction.RandomRows
noncomputable section
open scoped Classical
open ResidualChecks FiniteProductLaw
variable {ι : Type*} [Fintype ι] {R k t b : ℕ}

theorem empty_draw (ht : 1 ≤ t) (hr : 1 ≤ Fintype.card ι) :
    ∃ v : Fin (checkBits (Fintype.card ι) (2*t)) → allRows ι, kept (2*t) v = ∅ := by
  by_contra! h
  have h₁ := expected_half (k := 2*t) (by omega) hr
  have h₂ (v : Fin (checkBits (Fintype.card ι) (2*t)) → allRows ι) :
      (1:ℝ) ≤ (kept (2*t) v).card := by
    exact_mod_cast (Finset.card_pos.mpr (h v))
  have h₃ := (expect_mono (uniformRowWeight_nonneg (allRows ι)) h₂).trans h₁
  rw [expect_const (uniformRowWeight_sum _)] at h₃
  norm_num at h₃

theorem empty_separated {v : Fin b → allRows ι} (he : kept (2*t) v = ∅) :
    Separated (drawn v) t := by
  intro y hy h
  by_contra! hn
  have hk : y ∈ kept (2*t) v :=
    Finset.mem_filter.mpr ⟨(short_iff y).mpr ⟨hy,by omega⟩,h⟩
  rw [he] at hk
  contradiction

theorem row_basis (H₀ : Matrix (Fin b) ι (ZMod 2)) (hs : Separated H₀ t) :
    ∃ h ≤ b, ∃ H : Matrix (Fin h) ι (ZMod 2), H.rank = h ∧ rowSpace H = rowSpace H₀ ∧
      LinearMap.ker H.mulVecLin = LinearMap.ker H₀.mulVecLin ∧ Separated H t := by
  obtain ⟨H,_,he,hh⟩ := exists_independent_row_matrix (rowSpace H₀)
  have hk : LinearMap.ker H.mulVecLin = LinearMap.ker H₀.mulVecLin := by
    rw [← orthogonal_rowSpace,← orthogonal_rowSpace,he]
  have hle : Module.finrank (ZMod 2) (rowSpace H₀) ≤ b :=
    H₀.rank_eq_finrank_span_row.symm.le.trans (H₀.rank_le_card_height.trans_eq (Fintype.card_fin _))
  refine ⟨_,hle,H,hh,he,hk,?_⟩
  intro y hy h
  have h' : y ∈ LinearMap.ker H.mulVecLin := h
  rw [hk] at h'
  exact hs y hy h'

theorem check_pair (ι : Type*) [Fintype ι] (ht : 1 ≤ t) (hr : 1 ≤ Fintype.card ι) :
    let b := checkBits (Fintype.card ι) (2*t)
    ∃ H₀ : Matrix (Fin b) ι (ZMod 2), Separated H₀ t ∧
      ∃ h ≤ b, ∃ H : Matrix (Fin h) ι (ZMod 2), H.rank = h ∧ rowSpace H = rowSpace H₀ ∧
        LinearMap.ker H.mulVecLin = LinearMap.ker H₀.mulVecLin ∧ Separated H t := by
  obtain ⟨v,hv⟩ := empty_draw ht hr
  exact ⟨drawn v,empty_separated hv,row_basis (drawn v) (empty_separated hv)⟩

end
end PaperMath.Correction.RandomRows
