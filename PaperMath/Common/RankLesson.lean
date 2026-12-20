module

public import PaperMath.Common.AdviceFee

/-! J.4. A fixed binary linear label of exactly rank many entries.
Both conversion maps are defined on all records, and do not need
the hidden word. A rank-zero label is the unique empty vector. -/
@[expose] public section
namespace PaperMath.RankLesson
noncomputable section
open scoped Classical
variable {ι ρ κ : Type*} [Fintype ι]

theorem convert_rows (M : Matrix ρ ι (ZMod 2)) (Q : Matrix κ ι (ZMod 2))
    (h : rowSpace Q ≤ rowSpace M) :
    ∃ E : (ρ → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2), ∀ x, E (M.mulVec x) = Q.mulVec x := by
  have hl (i : κ) : Q.row i ∈ rowSpace M :=
    h (Submodule.subset_span (Set.mem_range_self i))
  choose g hg using fun i => exists_recordDecoder M (hl i)
  refine ⟨LinearMap.pi g,fun x => ?_⟩
  funext i
  exact hg i x

structure Label (M : Matrix ρ ι (ZMod 2)) where
  Q : Matrix (Fin M.rank) ι (ZMod 2)
  independent : LinearIndependent (ZMod 2) Q.row
  full : rowSpace Q = rowSpace M
  encode : (ρ → ZMod 2) →ₗ[ZMod 2] (Fin M.rank → ZMod 2)
  D : Matrix ρ (Fin M.rank) (ZMod 2)
  teaches : ∀ x, encode (M.mulVec x) = Q.mulVec x
  recovers : M = D * Q

theorem exists_label [Finite ρ] (M : Matrix ρ ι (ZMod 2)) : Nonempty (Label M) := by
  have hs : ∃ Q : Matrix (Fin M.rank) ι (ZMod 2),
      LinearIndependent (ZMod 2) Q.row ∧ rowSpace Q = rowSpace M := by
    rw [M.rank_eq_finrank_span_row]
    obtain ⟨Q,h1,h2,_⟩ := exists_independent_row_matrix (rowSpace M)
    exact ⟨Q,h1,h2⟩
  obtain ⟨Q,hq,h⟩ := hs
  obtain ⟨E,hE⟩ := convert_rows M Q h.le
  obtain ⟨B,hB⟩ := convert_rows Q M h.ge
  refine ⟨⟨Q,hq,h,E,LinearMap.toMatrix' B,hE,?_⟩⟩
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,hB]

namespace Label
variable {M : Matrix ρ ι (ZMod 2)} (L : Label M)

theorem decoded (x : ι → ZMod 2) : L.D.mulVec (L.encode (M.mulVec x)) = M.mulVec x := by
  rw [L.teaches,Matrix.mulVec_mulVec,← L.recovers]

theorem empty (h : M.rank = 0) (r s : ρ → ZMod 2) : L.encode r = L.encode s := by
  funext i
  have := i.isLt
  omega

end Label
end
end PaperMath.RankLesson
