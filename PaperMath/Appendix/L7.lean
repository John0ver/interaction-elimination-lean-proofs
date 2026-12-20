module

public import PaperMath.Common.GraphAcquisition
public import PaperMath.Common.GraphAbsorb

/-! Lemma L.7. The residual comparison and the uniform-prior lower bound apply to a single ongoing protocol. They give a universal constant 1/584, independently of attainment. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees JIsolation
variable {g : ℕ} {W : Workflow (Fin r) (Fin n) 1} {f : Profile (Fin r)} {b : Bool}

theorem two_lower_bounds (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w*W.L)
    (Z : W.Presentation f b) :
    W.γ * mass W.M ≤ 8 * worst f ∧ W.γ * acquisition r W.L ≤ 576 * worst f := by
  obtain ⟨ha,hb⟩ := kernel_price Z he hp
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hf := ha.trans hb
  have hz : 0 ≤ worst f :=
    le_trans (by have hm := zero_le_one.trans h.one_mass; have hw := W.γpos; positivity) hf
  rw [div_le_iff₀ (by positivity)] at hf
  have hk : W.γ * mass W.M ≤ 8 * worst f := by
    linarith only [hf,mul_le_mul_of_nonneg_right BSC.log_seven_lt_two.le hz]
  refine ⟨hk,?_⟩
  rcases le_total W.L (r:ℝ) with hl|hl
  · linarith only [acquisition_price Z he hp hl]
  obtain ⟨h1,h2,h3⟩ := h.acquire_high hl
  exact (mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) W.γpos.le).trans
    (hk.trans (mul_le_mul_of_nonneg_right (by norm_num) hz))

theorem appendix_L7 (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (Z : W.Presentation f b) :
    W.γ * (mass W.M + acquisition r W.L) / 584 ≤ worst f := by
  obtain ⟨h1,h2⟩ := two_lower_bounds h he hp.1 Z
  linarith only [h1,h2]

end
end PaperMath.Graph
