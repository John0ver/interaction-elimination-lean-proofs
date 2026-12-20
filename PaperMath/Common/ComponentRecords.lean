module

public import PaperMath.Common.ComponentMass
public import PaperMath.Common.MaskedHidden

/-! N.12–N.13 with arbitrary earlier-block masks. The geometric
bounds are obtained directly from A.3 and K.1 before any fee estimate. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open Masked
open scoped Classical
variable {m r q : ℕ}

abbrev Forest (r q : ℕ) := Components r q (Fin (r-q))

namespace Components
variable (T : Forest r q) (P : Mask m r (Fin (r-q)))

theorem rows : LinearIndependent (ZMod 2) T.Q.row := T.independent (Fintype.card_fin _)

theorem unknown (j : Fin m) (i : Fin r) (x : Pos m r → ZMod 2) :
    ∃ y, (records T.Q P).mulVec y = (records T.Q P).mulVec x ∧
      (∀ t : Pos m r, t.1 < j → y t = x t) ∧ y (j,i) ≠ x (j,i) :=
  hidden T.Q P T.rows j i (T.marker_mem (T.part i)) (by simp [marker_apply]) x

theorem no_decoder (j : Fin m) (i : Fin r) :
    ¬ ∃ f : (Rows m (Fin (r-q)) → ZMod 2) → ({t : Pos m r // t.1 < j} → ZMod 2) → ZMod 2,
      ∀ x, f ((records T.Q P).mulVec x) (fun t => x t.val) = x (j,i) := by
  rintro ⟨f,hf⟩
  obtain ⟨y,hy,hp,hi⟩ := T.unknown P j i 0
  have he : (fun t : {t : Pos m r // t.1 < j} => y t.val) =
      (fun t => (0 : Pos m r → ZMod 2) t.val) := funext fun t => hp _ t.property
  have h := hf y
  rw [hy,he,hf] at h
  exact hi h.symm

theorem null : Fintype.card (Pos m r) - (records T.Q P).rank = m*q := by
  have h := T.rank_sum
  rw [Masked.nullity T.Q P T.rows,Fintype.card_fin,show r - (r - q) = q by omega]

theorem appendix_N13 (hr : 1 ≤ r) :
    (∀ j : Fin m, stageKnowledge (rowSpace (records T.Q P)) stage j.val =
      (rowSpace T.Q).map (coordinateEquiv (coord r j).symm).toLinearMap) ∧
    (records T.Q P).rank = m*(r-q) ∧
    orthogonal (rowSpace T.Q) = Submodule.span (ZMod 2) (Set.range T.marker) ∧
    workflowTker (records T.Q P) stage = (m:ℝ)*q ∧
    workflowPhi (records T.Q P) stage = (m:ℝ)*geometricF (rowSpace T.Q) ∧
    (m:ℝ) * Real.sqrt r / 4 ≤ workflowPhi (records T.Q P) stage ∧
    workflowPhi (records T.Q P) stage ≤ (m:ℝ)*((q:ℝ) + 3 * residualScale r) := by
  refine ⟨fun j => (knowledge T.Q P T.rows j).trans (reindex _ _),
    by rw [Masked.rank T.Q P T.rows,Fintype.card_fin],T.span,
    by rw [residual_eq T.Q P T.rows,T.appendix_N16],phi_eq T.Q P T.rows,?_⟩
  have hl := sqrt_quarter_le_geometricF (rowSpace T.Q) (by simpa using hr)
  have hu := (geometricF_le_geometricG (rowSpace T.Q)).trans
    (geometricG_residual_upper (rowSpace T.Q))
  rw [Fintype.card_fin] at hl hu
  change geometricF (rowSpace T.Q) ≤ residual T.Q + 3 * residualScale r at hu
  rw [T.appendix_N16] at hu
  rw [phi_eq T.Q P T.rows,mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)⟩

end Components
end
end PaperMath.Relational
