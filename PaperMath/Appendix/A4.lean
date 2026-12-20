module

public import PaperMath.Common.CoordinateLifting
public import PaperMath.Appendix.GPowerConstruction

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section

/-- Full mathematical statement of Lemma A.4, physical page 20. The universal
constant in (A.11) is explicitly 3. Dimension zero is included. -/
theorem appendix_A4 (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    (geometricG W ≤ (Fintype.card ι : ℝ) - (Module.finrank (ZMod 2) W : ℝ) +
      geometricG (⊤ : Submodule (ZMod 2) (Fin (Module.finrank (ZMod 2) W) → ZMod 2))) ∧
    geometricG (⊤ : Submodule (ZMod 2) (Fin 0 → ZMod 2)) = 0 ∧
    geometricF W ≤ geometricG W ∧
    geometricG W ≤ (Fintype.card ι : ℝ) - (Module.finrank (ZMod 2) W : ℝ) +
      3 * Real.sqrt ((Module.finrank (ZMod 2) W : ℝ) *
        Real.logb 2 ((Module.finrank (ZMod 2) W : ℝ) + 1)) := by
  refine ⟨appendix_A4_lifting W, geometricG_zero_coordinates,
    geometricF_le_geometricG W, ?_⟩
  have h := geometricG_complete_upper (Module.finrank (ZMod 2) W)
  have hlift := appendix_A4_lifting W
  linarith

end
end PaperMath
