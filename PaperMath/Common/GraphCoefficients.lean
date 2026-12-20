module

public import PaperMath.Common.GraphSketch
public import PaperMath.Common.GraphBasis
public import PaperMath.Common.RankSelection

/-! L.5. Each list of available parity rows has a unique coefficient matrix in any incidence row basis. Select independent rows of the actual stack. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {b g : ℕ}

theorem RowBasis.combinations (B : RowBasis D) (C : Mat b B.rows) :
    rowSpace (C * B.Q) ≤ rowSpace D := by
  apply le_trans _ B.span.le
  exact row_le_of_kernel (by
    intro z hz
    rw [← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero])

def RowBasis.drawOf (B : RowBasis D) (b : ℕ) (C : Mat b B.rows) : Draw D b :=
  fun i => ⟨(C * B.Q).row i, B.combinations C (Submodule.subset_span ⟨i,rfl⟩)⟩

theorem RowBasis.coefficient_count (B : RowBasis D) (b : ℕ) :
    Fintype.card (Mat b B.rows) = 2^(b*D.rank) ∧ Fintype.card (Draw D b) = 2^(b*D.rank) := by
  have he : Module.finrank (ZMod 2) (rowSpace D) = D.rank := D.rank_eq_finrank_span_row.symm
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := rowSpace D)
  rw [he,ZMod.card] at h
  constructor
  · change Fintype.card (Fin b → Fin B.rows → ZMod 2) = _
    rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_fin,
      ← pow_mul,B.size,Nat.mul_comm]
  · change Fintype.card (Fin b → rowSpace D) = _
    rw [Fintype.card_fun,Fintype.card_fin,h,← pow_mul,Nat.mul_comm]

theorem RowBasis.draw_bijective (B : RowBasis D) (b : ℕ) : Function.Bijective (B.drawOf b) := by
  have h := B.coefficient_count b
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,h.1.trans h.2.symm⟩
  intro C E hCE
  ext i j
  have hrow : Matrix.vecMul (C i) B.Q = Matrix.vecMul (E i) B.Q :=
    congrArg Subtype.val (congrFun hCE i)
  exact congrFun ((Matrix.vecMul_injective_iff.mpr B.independent) hrow) j

theorem selected_sketch (P : Boundary D g) (R : Draw D b) :
    ∃ (S : Sketch P R) (e : Fin S.bits ↪ (Fin P.bits ⊕ Fin b)),
      S.H = (stack P R).submatrix e id := by
  obtain ⟨e,L,hL,hr,_⟩ := RankLesson.select_rows (stack P R)
  exact ⟨⟨_,L.Q,L.independent,hr,L.full⟩,e,hL⟩

end
end PaperMath.Graph
