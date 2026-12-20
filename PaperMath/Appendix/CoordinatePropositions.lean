module

public import PaperMath.Common.NonlinearCoordinateLifting
public import PaperMath.Common.CoordinateSlicing

/-! Propositions 4.2 and 4.3: final-paper physical pages 11, 22, and 47. -/

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- The zero-dimensional convention and no-knowledge special cases in Proposition 4.2. -/
theorem proposition_4_2_boundaries :
    geometricF (⊤ : Submodule (ZMod 2) (Fin 0 → ZMod 2)) = 0 ∧
    geometricF (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = (Fintype.card ι : ℝ) ∧
    geometricG (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = (Fintype.card ι : ℝ) :=
  ⟨geometricF_of_card_zero _ (by simp), geometricF_bot, geometricG_bot⟩

theorem geometricF_top_finrank_le (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricF (⊤ : Submodule (ZMod 2) (Fin (Module.finrank (ZMod 2) W) → ZMod 2)) ≤
      geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) := by
  obtain ⟨a, _, _⟩ := exists_informationCoordinates W
  have hr : Module.finrank (ZMod 2) W ≤ Fintype.card ι := by
    simpa using Fintype.card_le_of_injective a a.injective
  have h := geometricF_top_fin_mono hr
  rw [geometricF_top_equiv (Fintype.equivFin ι).symm] at h
  exact h

/-- All inequalities in Proposition 4.3, including the separately stated F_h ≤ F_r. -/
theorem proposition_4_3 (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) ≤ geometricF W ∧
    geometricF W ≤ (Fintype.card ι : ℝ) - (Module.finrank (ZMod 2) W : ℝ) +
      geometricF (⊤ : Submodule (ZMod 2) (Fin (Module.finrank (ZMod 2) W) → ZMod 2)) ∧
    geometricF (⊤ : Submodule (ZMod 2) (Fin (Module.finrank (ZMod 2) W) → ZMod 2)) ≤
      geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) ∧
    (Fintype.card ι : ℝ) - (Module.finrank (ZMod 2) W : ℝ) +
        geometricF (⊤ : Submodule (ZMod 2) (Fin (Module.finrank (ZMod 2) W) → ZMod 2)) ≤
      (Fintype.card ι : ℝ) - (Module.finrank (ZMod 2) W : ℝ) +
        geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) := by
  exact ⟨geometricF_top_le W, geometricF_le_rank_envelope W, geometricF_top_finrank_le W,
    add_le_add le_rfl (geometricF_top_finrank_le W)⟩

omit [Fintype ι] in
/-- For every rank h ≤ r the maximum is attained by coordinate knowledge,
and its exact value is r-h+F_h. The witness is explicitly a coordinate span. -/
theorem proposition_4_3_maximum {h r : ℕ} (hr : h ≤ r) :
    ∃ s : Set (Fin r), Fintype.card s = h ∧
      Module.finrank (ZMod 2) (coordinateSpace s) = h ∧
      geometricF (coordinateSpace s) = (r : ℝ) - (h : ℝ) +
        geometricF (⊤ : Submodule (ZMod 2) (Fin h → ZMod 2)) ∧
      ∀ W : Submodule (ZMod 2) (Fin r → ZMod 2), Module.finrank (ZMod 2) W = h →
        geometricF W ≤ geometricF (coordinateSpace s) := by
  let a : Fin h ↪ Fin r := ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
  let s : Set (Fin r) := Set.range a
  let : Fintype s := @Subtype.fintype (Fin r) (fun i => i ∈ s) (Classical.decPred _) inferInstance
  have hs : Fintype.card s = h := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (Equiv.ofInjective a a.injective)).symm
  have hdim : Module.finrank (ZMod 2) (coordinateSpace s) = h := by
    rw [finrank_coordinateSpace, hs]
  have hval : geometricF (coordinateSpace s) = (r : ℝ) - (h : ℝ) +
      geometricF (⊤ : Submodule (ZMod 2) (Fin h → ZMod 2)) := by
    have hv := proposition_4_2 s
    rw [hs] at hv
    simpa only [Fintype.card_fin, Nat.cast_sub hr] using hv
  refine ⟨s, hs, hdim, hval, ?_⟩
  intro W hW
  rw [hval]
  have hbound := geometricF_le_rank_envelope W
  rw [hW] at hbound
  simpa only [Fintype.card_fin] using hbound

end
end PaperMath
