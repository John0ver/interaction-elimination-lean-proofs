module

public import PaperMath.Common.PowerCheckGeometry
public import PaperMath.Common.GeometricUpperOptimization
public import PaperMath.Common.CubeGeometry

@[expose] public section

namespace PaperMath
noncomputable section

/-- The optimized upper bound in (A.8), obtained from the actually constructed
power checks rather than a hypothesized coding estimate. Includes r=0. -/
theorem geometricG_complete_upper (r : ℕ) :
    geometricG (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) := by
  by_cases hr : 1 ≤ r
  · apply optimize_binary_log_bound hr
    intro t
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      geometricG_top_le_powerChecks_realCeil r t
  · have hr0 : r = 0 := by omega
    subst r
    simpa using geometricG_le_card (⊤ : Submodule (ZMod 2) (Fin 0 → ZMod 2))

theorem geometricF_complete_upper (r : ℕ) :
    geometricF (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) :=
  (geometricF_le_geometricG _).trans (geometricG_complete_upper r)

/-- The numerical conclusions of the power-check construction, final PDF
physical page 57, (G.6)-(G.7). The imported PowerChecks and PowerCheckGeometry
modules supply the field, points, rank bound, minimum distance, and certificate.
Construction running time is outside the user-requested mathematical scope. -/
theorem appendix_G_power_checks (r : ℕ) :
    (∀ t : ℕ, geometricG (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      (t * ⌈Real.logb 2 (r + 1 : ℕ)⌉₊ : ℕ) + (r : ℝ) / (2 * t + 1 : ℕ)) ∧
    geometricG (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) ∧
    geometricF (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      3 * Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) :=
  ⟨geometricG_top_le_powerChecks_realCeil r, geometricG_complete_upper r,
    geometricF_complete_upper r⟩

end
end PaperMath
