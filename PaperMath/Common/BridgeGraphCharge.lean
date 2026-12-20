module

public import PaperMath.Common.BridgeGraph
public import PaperMath.Common.GraphBoundaryRows

/-! L.15. Realize actual rows of the boundary matrix and retain the intermediate r/g estimate on that same lesson. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph
variable {n r g : ℕ} {γ : ℝ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

/-- The same label is used in the bound before and after substituting the
uniform certificate mass r/g. -/
theorem prescribed_L15 (h : HighGirth D g) (hγ : 0 < γ) (P : Boundary D g) :
    let W := single D h.large hγ
    let Z := (r:ℝ)*Real.log ((r:ℝ)+1)
    ∃ Q : Strategy W (Rows W P.spaces → ZMod 2), Taught W P.lesson Q ∧
      worst Q.fees ≤ charge r γ P.bits (Graph.mass P.H) Z ∧
      charge r γ P.bits (Graph.mass P.H) Z ≤ charge r γ P.bits ((r:ℝ)/g) Z ∧
      charge r γ P.bits ((r:ℝ)/g) Z ≤ upperCoeff * γ * unitCost r := by
  let W := single D h.large hγ
  obtain ⟨Q,hQ,hw⟩ := prescribed W P.lesson (h.access hγ).1
  change worst Q.fees ≤ γ * LinearStageExecution.size P.spaces + γ * Graph.price r *
      ((2^34:ℝ) * (L r * LinearStageExecution.mass P.spaces +
      RankSums.P (stageWidth (stage r)) + L r / (Fintype.card (Fin r):ℝ)^2)) at hw
  rw [P.bits_eq,P.mass_eq,OneBlock.acq,Fintype.card_fin] at hw
  refine ⟨Q,hQ,hw,?_,?_⟩
  · have hl := L_pos h.pos
    have hp := price_pos h.pos
    unfold charge
    gcongr
    exact P.distance.upper h.gpos
  · have ht := (h.access hγ).2.2
    change RankSums.P (stageWidth (stage r)) ≤ 64 * L r * (16*unitCost r) at ht
    rw [OneBlock.acq,Fintype.card_fin] at ht
    have hs := h.bits_unit P
    have hm : (r:ℝ)/g ≤ 32 * unitCost r := by
      rw [unitCost,← mul_div_assoc]
      exact h.ratio
    exact charge_bound h.pos hγ (Nat.cast_nonneg _) (by positivity) (unit_one h.pos)
      (by linarith [unit_one h.pos]) ht

theorem equation_L15 (h : HighGirth D g) (hγ : 0 < γ) :
    let W := single D h.large hγ
    ∃ (B : Complete.PowerRows n (g-1)) (P : Boundary D g)
      (j : Fin P.bits ↪ Fin ((g-1)*BCH.ell n))
      (Q : Strategy W (Rows W P.spaces → ZMod 2)),
      P.H = (powerMatrix B * D).submatrix j id ∧ P.bits ≤ 4 * BCH.ell r ^ 2 ∧
      Taught W P.lesson Q ∧
      (∀ x c, Q.encode (D.mulVec x) c = P.H.mulVec x (P.order c.1 c.2)) ∧
      (∀ s x, x ∈ Correction.cell P.H s →
        IsCertificate x (Correction.cell P.H s) (fun _ => 1/(g:ℝ))) ∧
      worst Q.fees ≤ charge r γ P.bits ((r:ℝ)/g) ((r:ℝ)*Real.log ((r:ℝ)+1)) ∧
      charge r γ P.bits ((r:ℝ)/g) ((r:ℝ)*Real.log ((r:ℝ)+1)) ≤
        upperCoeff * γ * unitCost r := by
  obtain ⟨B,P,j,hj,_,_,hc⟩ := appendix_L2_rows h.2.1.1.1 h.2.1.2.2.2.2
  obtain ⟨Q,hQ,hf,hm,hu⟩ := prescribed_L15 h hγ P
  refine ⟨B,P,j,Q,hj,h.size P,hQ,?_,hc,hf.trans hm,hu⟩
  intro x c
  rw [hQ.2.2.1]
  exact P.send x c.1 c.2

end
end PaperMath.Bridge
