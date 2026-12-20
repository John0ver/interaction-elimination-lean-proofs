module

public import PaperMath.Common.GraphBoundary
public import PaperMath.Common.RankSelection

/-! L.2–L.3. Use the full expansion of the odd powers before selecting actual independent rows of the product. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

variable {g : ℕ}

/-- The binary matrix before choosing any independent rows. -/
abbrev powerMatrix (B : Complete.PowerRows n (g-1)) :=
  PowerLocator.expanded B.points (g-1) B.coord

theorem equation_L3_boundary (B : Complete.PowerRows n (g-1)) (y : Bits n) (j : Fin (g-1)) :
    B.coord.symm ((powerMatrix B).mulVec y) j =
    ∑ v, (if y v = 0 then (0 : Complete.Extension n) else 1) *
      B.points v ^ (2*(j.val+1)-1) := by
  rw [powerMatrix,PowerLocator.expanded_apply,LinearEquiv.symm_apply_apply,
    powerCheckLinearMap_apply,binaryPowerCheck,show 2*(j.val+1)-1 = 2*j.val+1 by omega]

theorem short_boundary (hD : Incidence D) (hG : Girth D g)
    (B : Complete.PowerRows n (g-1)) {z : Bits r} (hz : z ≠ 0) (hw : wt z < g) :
    0 < wt (D.mulVec z) ∧ wt (D.mulVec z) ≤ 2 * wt z ∧
    2 * wt z ≤ 2 * (g-1) ∧ (powerMatrix B).mulVec (D.mulVec z) ≠ 0 := by
  have hne : D.mulVec z ≠ 0 := fun h => (not_le_of_gt hw) (hG.lower hz h)
  have h := boundary_weight hD z
  refine ⟨wt_pos hne,h,by omega,?_⟩
  intro hzero
  have hh : 2*(g-1)+1 ≤ wt (D.mulVec z) := B.separated _ hne
    (kernel_of_rows B.rows.le _ hzero)
  omega

theorem appendix_L2_rows (hD : Incidence D) (hG : Girth D g) :
    ∃ (B : Complete.PowerRows n (g-1)) (P : Boundary D g)
      (j : Fin P.bits ↪ Fin ((g-1)*BCH.ell n)),
      P.H = (powerMatrix B * D).submatrix j id ∧
      rowSpace P.H = rowSpace (powerMatrix B * D) ∧
      (∀ z, P.H.mulVec z = 0 ↔ (powerMatrix B).mulVec (D.mulVec z) = 0) ∧
      ∀ s x, x ∈ Correction.cell P.H s →
        IsCertificate x (Correction.cell P.H s) (fun _ => 1/(g:ℝ)) := by
  obtain ⟨B,_,_⟩ := boundary_basis hD hG
  let A := powerMatrix B * D
  obtain ⟨j,L,hj,hk,_,_,hiff⟩ := RankLesson.select_rows A
  have ha : rowSpace A ≤ rowSpace D := row_le_of_kernel (by
    intro x hx
    rw [show A = powerMatrix B * D from rfl,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero])
  have hl : A.rank ≤ (g-1)*BCH.ell n :=
    A.rank_le_card_height.trans_eq (Fintype.card_fin _)
  have hc (z) : L.Q.mulVec z = 0 ↔ (powerMatrix B).mulVec (D.mulVec z) = 0 := by
    simpa only [A,Matrix.mulVec_zero,Matrix.mulVec_mulVec] using hiff z 0
  have hd : Distance L.Q g := by
    intro z hz h
    exact le_of_not_gt (fun hw => (short_boundary hD hG B hz hw).2.2.2 ((hc z).mp h))
  exact ⟨B,⟨A.rank,L.Q,L.independent,hk,L.full.le.trans ha,hl,hd⟩,j,hj,L.full,hc,
    fun s _ hx => hd.certificate hG.pos s hx⟩

end
end PaperMath.Graph
