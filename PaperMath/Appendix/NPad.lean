module

public import PaperMath.Appendix.CrossStageWitness

/-! N.2. Adding independent coordinates anywhere in the later partition preserves stage-space equality, even though neither record determines the other. -/
@[expose] public section
namespace PaperMath.CrossStageWitness
noncomputable section
open scoped Classical
variable {κ : Type*} {A : Matrix (Fin 2) (Fin 3) (ZMod 2)}

theorem restrict_row {v : Fin 3 ⊕ κ → ZMod 2}
    (hv : v ∈ rowSpace (pad A κ)) :
    (fun i => v (.inl i)) ∈ rowSpace A ∧ ∀ j, v (.inr j) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact ⟨Submodule.subset_span ⟨i,rfl⟩,fun j => rfl⟩
  | zero => exact ⟨Submodule.zero_mem _,fun j => rfl⟩
  | add v w _ _ ih jh =>
    exact ⟨Submodule.add_mem _ ih.1 jh.1,fun j => by simp [ih.2 j,jh.2 j]⟩
  | smul a v _ ih =>
    exact ⟨Submodule.smul_mem _ a ih.1,fun j => by simp [ih.2 j]⟩

theorem extend_row {v : BinaryWord 3} (hv : v ∈ rowSpace A) :
    Sum.elim v (0 : κ → ZMod 2) ∈ rowSpace (pad A κ) := by
  let L : BinaryWord 3 →ₗ[ZMod 2] (Fin 3 ⊕ κ → ZMod 2) :=
    { toFun := fun y => Sum.elim y 0
      map_add' := by intro x y; ext (i|j) <;> simp
      map_smul' := by intro a y; ext (i|j) <;> simp }
  change L v ∈ _
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span ⟨i,by ext (k|j) <;> rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

variable {m : ℕ} (s : Fin 3 ⊕ κ → Fin m)
  (hs : ∀ i, (s (.inl i)).val = (maskedStage i).val)

include hs in
theorem pad_stage_le {B : Matrix (Fin 2) (Fin 3) (ZMod 2)} (j : ℕ)
    (h : stageKnowledge (rowSpace A) maskedStage j ≤ stageKnowledge (rowSpace B) maskedStage j) :
    stageKnowledge (rowSpace (pad A κ)) s j ≤ stageKnowledge (rowSpace (pad B κ)) s j := by
  rintro _ ⟨v,⟨hv,hv'⟩,rfl⟩
  obtain ⟨hr,hz⟩ := restrict_row hv
  have he : (fun i => v (.inl i)) ∈ prefixKnowledge (rowSpace A) maskedStage (j+1) :=
    ⟨hr,fun i hi => hv' (.inl i) (by rw [hs]; exact hi)⟩
  obtain ⟨w,⟨hw,hw'⟩,heq⟩ := h (show currentRestriction maskedStage j (fun i => v (.inl i))
    ∈ stageKnowledge (rowSpace A) maskedStage j from ⟨_,he,rfl⟩)
  refine ⟨Sum.elim w 0,⟨extend_row hw,?_⟩,?_⟩
  · rintro (i|k) hi
    · rw [hs] at hi
      exact hw' i hi
    · rfl
  · funext a
    rcases a with ⟨i|k,hi⟩
    · rw [hs] at hi
      exact congrFun heq ⟨i,hi⟩
    · exact (hz k).symm

include hs in
theorem padded_equivalence (j : Fin m) :
    stageKnowledge (rowSpace (pad maskedMatrix κ)) s j.val =
      stageKnowledge (rowSpace (pad directMatrix κ)) s j.val := by
  have hh : stageKnowledge (rowSpace maskedMatrix) maskedStage j.val =
      stageKnowledge (rowSpace directMatrix) maskedStage j.val := by
    by_cases hj : j.val < 2
    · exact appendix_N_incomparable_records.1 ⟨j.val,hj⟩
    · have e (i : {i // (maskedStage i).val = j.val}) : False :=
        hj (i.property ▸ (maskedStage i.val).isLt)
      have he (A : Matrix (Fin 2) (Fin 3) (ZMod 2)) :
          stageKnowledge (rowSpace A) maskedStage j.val = ⊥ := by
        apply le_antisymm _ bot_le
        intro v _
        rw [Submodule.mem_bot]
        exact funext fun i => (e i).elim
      rw [he,he]
  exact le_antisymm (pad_stage_le s hs _ hh.le) (pad_stage_le s hs _ hh.ge)

end
end PaperMath.CrossStageWitness
