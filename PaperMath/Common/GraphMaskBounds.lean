module

public import PaperMath.Common.GraphBlockPrices

/-! L.21 and L.22. Compare total width confidence with the local width in each block. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
open Calibration (N)
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {m : ℕ} (F : Family m r)

include F in
theorem Family.equation_L21 :
    Calibration.P m r ≤ (N m r:ℝ) * Real.log ((N m r:ℝ)+1) ∧
    (N m r:ℝ) * Real.log ((N m r:ℝ)+1) ≤ (1+(m:ℝ)*r)*BCH.ell (N m r)*Real.log 2 := by
  refine ⟨F.proposal_le,?_⟩
  rw [show 1 + (m:ℝ)*r = (N m r:ℝ) by simp [N],mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_le_ell _) (Nat.cast_nonneg _)

theorem Family.equation_L22 :
    let a := (BCH.ell r:ℝ)
    let B := (BCH.ell (N m r):ℝ)
    let C := (16*1024/20:ℝ) * Real.log 2
    (m:ℝ)*r/(20*a) ≤ F.res ∧
    (1+(m:ℝ)*r)*B*Real.log 2 ≤ C*B*m*r ∧
    C*B*m*r ≤ C*B^2*m*r/a ∧ C*B^2*m*r/a ≤ 16*L (N m r)*F.phi := by
  let a := (BCH.ell r:ℝ)
  let B := (BCH.ell (N m r):ℝ)
  let C := (16*1024/20:ℝ) * Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := Nat.cast_pos.mpr (BCH.ell_pos F.pos)
  have hb : a ≤ B := Nat.cast_le.mpr F.ell_le
  have hp := ha.trans_le hb
  have hc : 0 < C := by unfold C; positivity
  have hr : 1 ≤ (m:ℝ)*r := by exact_mod_cast Nat.mul_pos F.positive F.pos
  have hm : (m:ℝ)*r/(20*a) ≤ F.res := by
    apply le_trans _ F.mass_bounds.1
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact le_of_eq (by unfold a unitCost; ring)
  refine ⟨hm,?_,?_,?_⟩
  · change (1+(m:ℝ)*r)*B*Real.log 2 ≤ C*B*m*r
    unfold C
    linarith only [mul_le_mul_of_nonneg_right hr (mul_pos hp hl).le,(mul_pos hp hl).le]
  · change C*B*m*r ≤ C*B^2*m*r/a
    rw [le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ C*B*m*r by positivity)]
  · change C*B^2*m*r/a ≤ _
    apply le_trans _ (mul_le_mul_of_nonneg_left (hm.trans F.geometry.1)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (L_pos F.total_pos).le))
    rw [L_eq]
    exact le_of_eq (by unfold a C B; ring)

end
end PaperMath.Graph
