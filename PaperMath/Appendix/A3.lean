module

public import PaperMath.Common.GeometricLowerBound
public import PaperMath.Appendix.G1
public import PaperMath.Appendix.GPowerConstruction

@[expose] public section

namespace PaperMath

noncomputable section

/-- Lemma A.3 in full, final PDF physical pages 19-20. The universal constants
are made explicit: 1/3 for the general nonlinear lower bound, 1/128 for the
fixed-linear packing bound, and 3 for the complete-knowledge upper bounds. -/
theorem appendix_A3 (r : ℕ) (W : Submodule (ZMod 2) (Fin r → ZMod 2)) (hr : 1 ≤ r) :
    (max 1 ((1 / 3 : ℝ) * Real.sqrt (r : ℝ)) ≤ geometricF W ∧
      geometricF W ≤ geometricG W ∧ geometricG W ≤ (r : ℝ)) ∧
    geometricF (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) ∧
    ((1 / 128 : ℝ) * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) ≤
      geometricG (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ∧
      geometricG (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
        3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1))) ∧
    geometricF (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) = 1 := by
  refine ⟨?_, geometricF_complete_upper r, ⟨?_, geometricG_complete_upper r⟩, ?_⟩
  · simpa using appendix_A3_lower_and_comparison W (by simpa using hr)
  · simpa using geometricG_packing_lower (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2))
  · exact geometricF_of_card_one _ (by simp)

end
end PaperMath
