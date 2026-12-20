module

public import PaperMath.Common.BridgeForestFees
public import PaperMath.Common.ForestUniform
public import PaperMath.Common.ForestOffsets

/-! N.3. An explicit balanced forest for every width and the simultaneous conclusions for every prefix matrix with the stated number of columns. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees


namespace ForestFees
open Relational BCH Masked
variable {m r : ℕ} {γ : ℝ}

theorem full_prefix (B : Setup m r γ) :
    ∃ T : Forest r (Relational.count r),
      (∀ a b, (Chains.fiber T.part a).card ≤ (Chains.fiber T.part b).card + 1) ∧
      ∀ P : Relational.Prefix.Matrices m r (r-Relational.count r),
      let W := B.job T.Q (Relational.Prefix.extend P)
      (∀ x (j : Fin m), (fun a => W.M.mulVec x ⟨j,a⟩) =
        (P j).mulVec (x ∘ Relational.Prefix.embed j) + T.Q.mulVec (fun i => x (j,i))) ∧
      (∀ j : Fin m, stageKnowledge (rowSpace W.M) W.stage j.val =
        (rowSpace T.Q).map (coordinateEquiv (coord r j).symm).toLinearMap) ∧
      W.M.rank = m * (r-Relational.count r) ∧
      W.residual = (m:ℝ) * Relational.count r ∧
      (∀ j x, (T.currentWords (Relational.Prefix.extend P) j x).toFinset.card =
        2 ^ Relational.count r) ∧
      (∀ j i x, ∃ y, W.M.mulVec y = W.M.mulVec x ∧
        (∀ t : Pos m r, t.1 < j → y t = x t) ∧ y (j,i) ≠ x (j,i)) ∧
      W.Matched ∧ W.Regime ∧
      small * γ * W.phi ≤ (classes W).ad ∧
      (classes W).ad ≤ (classes W).pre ∧
      ∃ f ∈ (Limited.product W).initial,
        (classes W).pre ≤ worst f ∧ worst f ≤ D2.feeConstant * γ * W.phi := by
  obtain ⟨T,hT⟩ := balanced_exists B.wide
  refine ⟨T,hT,?_⟩
  intro P W
  let U := Relational.Prefix.extend P
  obtain ⟨_,hr,_,ht,_⟩ := T.appendix_N13 U B.pos
  refine ⟨Relational.Prefix.equation_N12 T.Q P,?_,hr,ht,T.local_count U,
    T.unknown U,B.matched_job _ _,Or.inr (T.regime U B),(attained T U B).2⟩
  intro j
  exact (Relational.Prefix.stage_space T.Q U T.rows j).trans (reindex _ _)

end ForestFees

end
end PaperMath.Bridge
