module

public import PaperMath.Appendix.A1Lifts

@[expose] public section

namespace PaperMath

variable {K ι ρ : Type*} [Field K] [Fintype ι] [Fintype ρ] {m : ℕ}

/-- Lemma A.1, all mathematical clauses.

`stage` encodes the ordered partition, using zero-based block numbers. The
existence of `[P_j,Q_j,0]` rows extending the previous basis is expressed by
`HasStageBasisExtension`: it gives the earlier basis, a basis for `W_j`, and an
extended basis whose new current restrictions are exactly that basis of `W_j`.
In particular the `Q_j` rows are independent and span `W_j`. The remaining
conjuncts are the paper's equations (A.1) and (A.2), with the actual matrix rank
and matrix kernel. No computational complexity assertion is included.
-/
theorem appendix_A1 (A : Matrix ρ ι K) (stage : ι → Fin m) :
    (∀ j : Fin m, HasStageBasisExtension (rowSpace A) stage j.val) ∧
    ((∑ j ∈ Finset.range m,
      Module.finrank K (stageKnowledge (rowSpace A) stage j)) = A.rank) ∧
    (∀ j : Fin m, orthogonal (stageKnowledge (rowSpace A) stage j.val) =
      (LinearMap.ker A.mulVecLin ⊓ suffixSupport stage j.val).map
        (currentRestriction stage j.val)) := by
  exact ⟨fun j => A1_basis_extension (rowSpace A) stage j.val,
    A1_dimension_sum A stage, fun j => A1_kernel_projection A stage j.val⟩

end PaperMath
