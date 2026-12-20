module

public import PaperMath.Common.GraphPacking
public import PaperMath.Common.GraphRank
public import PaperMath.Common.GraphBoundary

/-! Lemma L.1, with an explicit boundary matrix and the uniform certificate on every affine fibre. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

theorem appendix_L1 {g : ℕ} (hD : Simple D) (hb : Bounded D)
    (hn : NoBridge D) (hd : dense n r) (hg : Girth D g) :
    ((r:ℝ)/(5*d₀ n) ≤ mass D ∧ mass D ≤ (r:ℝ)/g) ∧
    ((r:ℝ)/8 ≤ D.rank ∧ (D.rank:ℝ) ≤ 2*r/5) ∧ g ≤ d₀ n ∧
    (∀ x e, ∃ y, D.mulVec y = D.mulVec x ∧ y e ≠ x e) ∧
    ∃ (B : Complete.PowerRows n (g-1)) (P : Boundary D g),
      rowSpace P.H = rowSpace (B.H * D) ∧ (∃ C : Mat P.bits n, P.H = C * D) ∧
      ∀ s x, x ∈ Correction.cell P.H s →
        IsCertificate x (Correction.cell P.H s) (fun _ => 1/(g:ℝ)) := by
  obtain ⟨B,P,hP⟩ := boundary_basis hD.1 hg
  obtain ⟨hr1,hr2⟩ := rank_bounds hD.1 hb hd
  have hr1' : (r:ℝ) ≤ 8 * D.rank := by exact_mod_cast hr1
  have hr2' : 5 * (D.rank:ℝ) ≤ 2*r := by exact_mod_cast hr2
  exact ⟨⟨mass_lower hD.1 hd,hg.distance.upper hg.pos⟩,⟨by linarith,by linarith⟩,
    girth_upper hD.1 hg hd,hn.unknown,B,P,hP,P.factor,
    fun s _ hx => P.distance.certificate hg.pos s hx⟩

end
end PaperMath.Graph
