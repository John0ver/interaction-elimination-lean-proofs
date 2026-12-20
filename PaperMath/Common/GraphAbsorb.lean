module

public import PaperMath.Common.GraphConverse
public import PaperMath.Common.GraphLesson

/-! L.45–L.48. The cubic width estimate absorbs the boundary overhead, and the decreasing acquisition scale is dominated by the residual mass in the high-confidence range. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open JIsolation
variable {g : ℕ} {ℓ : ℝ}

theorem HighGirth.square_mass (h : HighGirth D g) :
    180*(BCH.ell r:ℝ)^2 ≤ mass D := by
  have h1 : 4*(BCH.ell r:ℝ)^2 ≤ unitCost r/900 :=
    h.communication.trans_eq (by unfold unitCost; ring)
  linarith only [h1,h.unit_mass.1]

theorem HighGirth.ell_mass (h : HighGirth D g) :
    (BCH.ell r:ℝ) ≤ mass D := by
  have ha : 1 ≤ (BCH.ell r:ℝ) := by exact_mod_cast BCH.ell_pos h.pos
  nlinarith only [ha,h.square_mass]

theorem HighGirth.one_mass (h : HighGirth D g) : 1 ≤ mass D :=
  le_trans (by exact_mod_cast BCH.ell_pos h.pos) h.ell_mass

theorem HighGirth.acquire_high (h : HighGirth D g) (hl : r ≤ ℓ) :
    acquisition r ℓ ≤ Real.log ((r:ℝ)+1) ∧
    Real.log ((r:ℝ)+1) ≤ BCH.ell r * Real.log 2 ∧
    (BCH.ell r:ℝ)*Real.log 2 ≤ mass D := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr h.pos
  refine ⟨(Complete.acquisition_anti r hr hl).trans_eq ?_,log_le_ell r,?_⟩
  · rw [acquisition,mul_comm,mul_div_cancel_right₀ _ hr.ne']
  · apply le_trans _ h.ell_mass
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])

theorem HighGirth.rank_cost (h : HighGirth D g) (P : Boundary D g) :
    (P.bits:ℝ) + 8*BCH.ell r ≤ mass D := by
  have ha : 1 ≤ (BCH.ell r:ℝ) := by exact_mod_cast BCH.ell_pos h.pos
  have hb : (P.bits:ℝ) ≤ 4*(BCH.ell r:ℝ)^2 := by exact_mod_cast h.size P
  nlinarith only [ha,hb,h.square_mass]

theorem HighGirth.ratio_mass (h : HighGirth D g) : (r:ℝ)/g ≤ 640*mass D := by
  have hl : (r:ℝ)/g ≤ 32*unitCost r := h.ratio.trans_eq (by unfold unitCost; ring)
  linarith only [hl,h.unit_mass.1]

end
end PaperMath.Graph
