module

public import PaperMath.Common.BasisLifts
public import PaperMath.Appendix.A1Matrix

@[expose] public section

namespace PaperMath

variable {K ι : Type*} [Field K] [Fintype ι] {m : ℕ}

/-- Restriction with both its source and target restricted to the knowledge
spaces used in the paper. -/
def stageMap (E : Submodule K (ι → K)) (stage : ι → Fin m) (j : ℕ) :
    prefixKnowledge E stage (j + 1) →ₗ[K] stageKnowledge E stage j where
  toFun v := ⟨currentRestriction stage j v.val, ⟨v.val, v.property, rfl⟩⟩
  map_add' := by intro v w; rfl
  map_smul' := by intro c v; rfl

omit [Fintype ι] in
theorem stageMap_surjective (E : Submodule K (ι → K)) (stage : ι → Fin m) (j : ℕ) :
    Function.Surjective (stageMap E stage j) := by
  rintro ⟨w, hw⟩
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨⟨v, hv⟩, rfl⟩

/-- Identify the restriction kernel with the preceding knowledge space. -/
def stageKernelEquiv (E : Submodule K (ι → K)) (stage : ι → Fin m) (j : ℕ) :
    LinearMap.ker (stageMap E stage j) ≃ₗ[K] prefixKnowledge E stage j where
  toFun x := ⟨x.val.val, by
    have hzero : currentRestriction stage j x.val.val = 0 := by
      exact congrArg Subtype.val x.property
    have hx : x.val.val ∈
        (LinearMap.ker ((currentRestriction (K := K) stage j).domRestrict
          (prefixKnowledge E stage (j + 1)))).map
            (prefixKnowledge E stage (j + 1)).subtype :=
      ⟨x.val, hzero, rfl⟩
    rw [currentRestriction_kernel] at hx
    exact hx⟩
  invFun x := ⟨⟨x.val, prefixKnowledge_mono E stage (Nat.le_succ j) x.property⟩, by
    apply Subtype.ext
    change currentRestriction stage j x.val = 0
    funext i
    exact x.property.2 i (by rw [i.property])⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

/-- Coordinate-free statement of extending the earlier basis by `[P,Q,0]` rows.
The new current restrictions form an actual basis, not just a spanning family. -/
def HasStageBasisExtension (E : Submodule K (ι → K)) (stage : ι → Fin m) (j : ℕ) : Prop :=
    ∃ (n h : ℕ)
      (bp : Module.Basis (Fin n) K (prefixKnowledge E stage j))
      (bw : Module.Basis (Fin h) K (stageKnowledge E stage j))
      (bq : Module.Basis (Fin n ⊕ Fin h) K (prefixKnowledge E stage (j + 1))),
      (∀ i, (bq (Sum.inl i)).val = (bp i).val) ∧
      (∀ i, currentRestriction stage j (bq (Sum.inr i)).val = (bw i).val)

/-- A basis of `U_{j-1}` is extended by rows whose current restrictions are a
basis of `W_j`. Each new row is supported in the past and current blocks, so
its coordinates have exactly the paper's `[P_j,Q_j,0]` form. -/
theorem A1_basis_extension (E : Submodule K (ι → K)) (stage : ι → Fin m) (j : ℕ) :
    HasStageBasisExtension E stage j := by
  classical
  obtain ⟨bk, bw, bq, hold, hnew⟩ :=
    exists_basis_extension_of_surjective (stageMap E stage j) (stageMap_surjective E stage j)
  refine ⟨_, _, bk.map (stageKernelEquiv E stage j), bw, bq, ?_, ?_⟩
  · intro i
    have h := congrArg Subtype.val (hold i)
    exact h
  · intro i
    exact congrArg Subtype.val (hnew i)

end PaperMath
