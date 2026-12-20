module

public import PaperMath.Common.GraphScale
public import PaperMath.Appendix.B1Geometry
public import PaperMath.Common.GeometricBasicBounds

/-! L.13 and the rank and nullity assertions. Absorb the actual residual scale into the packing bound and apply K.1 to the record space. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {g : ℕ}

theorem ell_log (r : ℕ) : Real.logb 2 ((r:ℝ)+1) ≤ BCH.ell r := by
  rw [BCH.ell_eq]
  exact Nat.le_ceil _

theorem root_absorb (hr : 1 ≤ r) (hc : 3600*BCH.ell r^3 ≤ r) :
    3 * Real.sqrt ((r:ℝ)*BCH.ell r) ≤ (r:ℝ)/(20*BCH.ell r) := by
  have ha : (0:ℝ) < BCH.ell r := Nat.cast_pos.mpr (BCH.ell_pos hr)
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hc' : 3600*(BCH.ell r:ℝ)^3 ≤ r := by exact_mod_cast hc
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ hr'.le
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc' hr'.le]

theorem HighGirth.residual_le (h : HighGirth D g) :
    3 * residualScale r ≤ (r:ℝ)/(20*BCH.ell r) :=
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (ell_log r) (Nat.cast_nonneg r))) (by norm_num : (0:ℝ) ≤ 3)).trans
      (root_absorb h.pos h.cube)

theorem row_mass (D : Mat n r) : tau 0 (orthogonal (rowSpace D) : Set (Bits r)) = mass D := by
  rw [orthogonal_rowSpace]
  rfl

theorem HighGirth.geometry (h : HighGirth D g) :
    mass D ≤ geometricF (rowSpace D) ∧
    geometricF (rowSpace D) ≤ geometricG (rowSpace D) ∧
    geometricG (rowSpace D) ≤ mass D + 3*residualScale r ∧
    mass D + 3*residualScale r ≤ 2 * mass D := by
  have h1 := Observation.residual_le_geometricF (rowSpace D)
  have h2 := geometricG_residual_upper (rowSpace D)
  rw [row_mass] at h1
  rw [row_mass,Fintype.card_fin] at h2
  exact ⟨h1,geometricF_le_geometricG _,h2,by linarith [h.residual_le,h.mass_lower]⟩

theorem HighGirth.rank_nullity (h : HighGirth D g) :
    r ≤ 8 * D.rank ∧ 5*D.rank ≤ 2*r ∧
    3*r ≤ 5*Module.finrank (ZMod 2) (LinearMap.ker D.mulVecLin) ∧
    8*Module.finrank (ZMod 2) (LinearMap.ker D.mulVecLin) ≤ 7*r := by
  obtain ⟨ha,hb⟩ := rank_bounds h.2.1.1.1 h.2.1.2.1 h.2.1.2.2.2.1
  have hr := D.mulVecLin.finrank_range_add_finrank_ker
  change D.rank + _ = _ at hr
  rw [Module.finrank_pi,Fintype.card_fin] at hr
  exact ⟨ha,hb,by omega,by omega⟩

theorem HighGirth.communication (h : HighGirth D g) :
    4*(BCH.ell r:ℝ)^2 ≤ (r:ℝ)/(900*BCH.ell r) := by
  have ha := BCH.ell_pos h.pos
  have hc : 3600*(BCH.ell r:ℝ)^3 ≤ r := by exact_mod_cast h.cube
  rw [le_div_iff₀ (by positivity)]
  linarith only [hc]

end
end PaperMath.Graph
