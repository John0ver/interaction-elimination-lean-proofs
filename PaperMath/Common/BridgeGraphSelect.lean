module

public import PaperMath.Common.BridgeGraphExactFee
public import PaperMath.Common.GraphFixedDraw
public import PaperMath.Common.GraphBoundaryRows

/-! L.47. Realize the charge using one set of boundary rows, coefficients and retained checks for every world and confidence. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph JIsolation
variable {n r g : ℕ} {W : Workflow (Fin r) (Fin n) 1}

/-- Both independent submatrices and the available-row coefficients are
kept in the statement. None may depend on the true word. -/
def SelectedGraph (A : GraphLesson W g) : Prop :=
  (∃ (B : Complete.PowerRows n (g-1)) (j : Fin A.base.bits ↪ Fin ((g-1)*BCH.ell n)),
    A.base.H = (powerMatrix B * W.M).submatrix j id) ∧
  (∀ B : RowBasis W.M, ∃ C, A.draw = B.drawOf (extra r (radius r W.δ)) C) ∧
  (∃ e : Fin A.sketch.bits ↪ (Fin A.base.bits ⊕ Fin (extra r (radius r W.δ))),
    A.sketch.H = (stack A.base A.draw).submatrix e id) ∧
  failure A.sketch.H W.p (Graph.samples W.δ) ≤ 7/32

theorem selected_rational {A : GraphLesson W g} (hs : SelectedGraph A)
    (a : Fin r → ℚ) (ha : W.p = fun i => (a i:ℝ)) :
    failureQ A.sketch.H a (Graph.samples W.δ) ≤ 7/32 := by
  have hf := hs.2.2.2
  rw [ha,failure_rational,show (7:ℝ)/32 = ((7/32:ℚ):ℝ) by norm_num,Rat.cast_le] at hf
  exact hf

theorem selected_L47 (h : HighGirth W.M g) (he : W.δ ≤ 1/8) :
    ∃ A : GraphLesson W g, SelectedGraph A ∧ A.act.Reliable ∧ A.act.Capped ∧
      A.profile ∈ (Limited.family W (Correction.hardCap r W.L)).linear ∧
      (A.sketch.H.rank:ℝ) ≤ A.base.bits + 8*(acquisition r W.L + BCH.ell r) ∧
      A.base.bits + 8*(acquisition r W.L + BCH.ell r) ≤ 8*(mass W.M + acquisition r W.L) ∧
      worst A.profile ≤ W.γ * A.sketch.H.rank + W.w * graphCharge r g W.L := by
  obtain ⟨B,P,j,hj,_⟩ := appendix_L2_rows h.2.1.1.1 h.2.1.2.2.2.2
  obtain ⟨Q⟩ := row_basis W.M
  obtain ⟨C,S,e,heq,hf⟩ := fixed_coefficients h W.noise W.δpos he P Q
  let R := Q.drawOf (extra r (radius r W.δ)) C
  have ha : Accurate S.H W.p W.δ := hf.trans (by norm_num)
  obtain ⟨E,hr,hc,hm,hu⟩ := equation_L34 h he S.independent S.legal S.distance ha
  let A : GraphLesson W g := ⟨P,R,S,ha,E⟩
  have hs : SelectedGraph A := by
    refine ⟨⟨B,j,hj⟩,?_,⟨e,heq⟩,hf⟩
    intro B'
    obtain ⟨T,hT⟩ := (B'.draw_bijective _).2 R
    exact ⟨T,hT.symm⟩
  refine ⟨A,hs,hr,hc,hm,?_,?_,(worst_le _).mpr (fun x _ => hu x)⟩
  · change (S.H.rank:ℝ) ≤ (P.bits:ℝ) + _
    rw [S.full]
    have hh : (S.bits:ℝ) ≤ P.bits + (extra r (radius r W.δ):ℝ) := by exact_mod_cast S.size
    exact hh.trans (add_le_add le_rfl (extra_bound W.δpos he (by have := h.large; omega)))
  · change (P.bits:ℝ) + 8*(acquisition r W.L + BCH.ell r) ≤ _
    linarith only [h.rank_cost P,h.one_mass]

end
end PaperMath.Bridge
