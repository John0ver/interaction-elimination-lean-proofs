module

public import PaperMath.Common.GraphBoundary
public import PaperMath.Common.GraphRandom

/-! L.31. Stack the short-boundary rows with one fixed draw, retaining their entire span in an independent matrix. All of the new labels factor through the original incidence record. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {g b : ℕ} {P : Boundary D g} {R : Draw D b}

def stack (P : Boundary D g) (R : Draw D b) :
    Matrix (Fin P.bits ⊕ Fin b) (Fin r) (ZMod 2) :=
  Matrix.of (Sum.elim P.H fun j => (R j).val)

theorem stack_le (P : Boundary D g) (R : Draw D b) : rowSpace (stack P R) ≤ rowSpace D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact P.legal (Submodule.subset_span (Set.mem_range_self i))
  | inr j => exact (R j).property

theorem le_stack (P : Boundary D g) (R : Draw D b) : rowSpace P.H ≤ rowSpace (stack P R) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨.inl i,rfl⟩

structure Sketch (P : Boundary D g) (R : Draw D b) where
  bits : ℕ
  H : Mat bits r
  independent : LinearIndependent (ZMod 2) H.row
  full : H.rank = bits
  span_eq : rowSpace H = rowSpace (stack P R)

theorem sketch_exists (P : Boundary D g) (R : Draw D b) : Nonempty (Sketch P R) := by
  obtain ⟨H,hi,hl,hr⟩ := exists_independent_row_matrix (rowSpace (stack P R))
  exact ⟨⟨_,H,hi,hr,hl⟩⟩

theorem Sketch.legal (S : Sketch P R) : rowSpace S.H ≤ rowSpace D :=
  S.span_eq.le.trans (stack_le _ _)

theorem Sketch.retains (S : Sketch P R) : rowSpace P.H ≤ rowSpace S.H :=
  (le_stack _ _).trans S.span_eq.ge

theorem Sketch.size (S : Sketch P R) : S.bits ≤ P.bits+b := by
  rw [← S.full,Matrix.rank_eq_finrank_span_row]
  change Module.finrank (ZMod 2) (rowSpace S.H) ≤ _
  rw [S.span_eq]
  exact (stack P R).rank_eq_finrank_span_row.symm.le.trans
    ((stack P R).rank_le_card_height.trans (by simp))

theorem Sketch.distance (S : Sketch P R) : Distance S.H g :=
  fun x hx hk => P.distance x hx (kernel_of_rows S.retains x hk)

theorem Sketch.miss (S : Sketch P R) (z : Bits r) (hz : S.H.mulVec z = 0) : Miss R z := by
  have hv : z ∈ orthogonal (rowSpace S.H) := by rw [orthogonal_rowSpace]; exact hz
  rw [S.span_eq,orthogonal_rowSpace] at hv
  change (stack P R).mulVec z = 0 at hv
  intro j
  exact congrFun hv (.inr j)

theorem Sketch.factor (S : Sketch P R) : ∃ C : Mat S.bits n, S.H = C * D := by
  obtain ⟨E,hE⟩ := RankLesson.convert_rows D S.H S.legal
  refine ⟨LinearMap.toMatrix' E,Matrix.mulVec_injective ?_⟩
  funext x
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,hE]

end
end PaperMath.Graph
