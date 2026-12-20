module

public import PaperMath.Common.CalibrationScale
public import PaperMath.Common.CalibrationLesson
public import PaperMath.Common.CoordinateLinear
public import PaperMath.Common.CubicScale

/-! F.1–F.2. The actual left coordinate projection and its exact
nonlinear and linear geometry. The masks are arbitrary. -/
@[expose] public section
namespace PaperMath.Calibration.Reveal
noncomputable section
open CoordinateRecord
open scoped Classical
variable {m r : ℕ}

def firstCoords (r : ℕ) : Fin (h r) ↪ Fin r :=
  ⟨Fin.castLE (Nat.sub_le _ _),fun _ _ e => Fin.ext (congrArg (fun i : Fin r => i.val) e)⟩

def S (r : ℕ) : Set (Fin r) := Set.range (firstCoords r)
def Q (r : ℕ) : Matrix (Fin (h r)) (Fin r) (ZMod 2) :=
  fun i => Pi.single (firstCoords r i) 1

theorem card_S (r : ℕ) : Fintype.card (S r) = h r := by
  let e : Fin (h r) ≃ S r := Equiv.ofInjective _ (firstCoords r).injective
  rw [← Fintype.card_congr e,Fintype.card_fin]

theorem Q_span (r : ℕ) : rowSpace (Q r) = coordinateSpace (S r) := by
  apply congrArg (Submodule.span (ZMod 2))
  ext v
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨⟨firstCoords r k,k,rfl⟩,?_⟩
    funext i
    simp [Q,Matrix.row,Pi.single_apply]
  · rintro ⟨⟨_,k,rfl⟩,rfl⟩
    refine ⟨k,?_⟩
    funext i
    simp [Q,Matrix.row,Pi.single_apply]

theorem Q_independent (r : ℕ) : LinearIndependent (ZMod 2) (Q r).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have ht := congrFun hg (firstCoords r i)
  rw [Finset.sum_apply,Finset.sum_eq_single i] at ht
  · simpa [Matrix.row,Q] using ht
  · intro j _ hj
    have hn : firstCoords r i ≠ firstCoords r j :=
      fun e => hj ((firstCoords r).injective e.symm)
    simp [Matrix.row,Q,Pi.single_eq_of_ne hn]
  · simp

theorem projection (x : Fin r → ZMod 2) (k : Fin (h r)) :
    (Q r).mulVec x k = x (firstCoords r k) := by
  change dotProduct (Pi.single (firstCoords r k) (1:ZMod 2)) x = _
  simp

theorem split (hr : 64 ≤ r) :
    let V := (⊤ : Submodule (ZMod 2) (Fin (h r) → ZMod 2))
    Masked.residual (Q r) = (s r:ℝ) ∧
    geometricF (rowSpace (Q r)) = (s r:ℝ) + geometricF V ∧
    geometricG (rowSpace (Q r)) = (s r:ℝ) + geometricG V := by
  dsimp only
  rw [Masked.residual,Q_span,coordinate_tau,proposition_4_2,appendix_F51,Fintype.card_fin,
    card_S,(half hr).2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem appendix_F2 (hr : 64 ≤ r) :
    (s r:ℝ) ≤ geometricF (rowSpace (Q r)) ∧
    geometricF (rowSpace (Q r)) ≤ geometricG (rowSpace (Q r)) ∧
    geometricG (rowSpace (Q r)) ≤ (s r:ℝ) + 4 * residualScale (h r) ∧
    (s r:ℝ) + 4 * residualScale (h r) ≤ 5 * (s r:ℝ) := by
  obtain ⟨_,hf,hg⟩ := split hr
  refine ⟨(le_add_of_nonneg_right (geometricF_nonneg _)).trans hf.ge,
    geometricF_le_geometricG _,?_,?_⟩
  · rw [hg]
    exact add_le_add le_rfl (Cubic.check_bound _)
  · have ht := (BCH.scale_mono (show h r ≤ r from Nat.sub_le _ _)).trans
      (ceil_bounds (show 1 ≤ r by omega)).2.1
    linarith

variable (P : Mask m r (h r))

theorem odd (j : Fin m) (k : Fin (h r)) :
    pastContribution stage j.succ.val
      ((records (Q r) P (even (Q r) P)).row ⟨j,k⟩) 1 = 1 := by
  rw [matched_parity]
  simp [Q]

theorem decode (a : Coeff m (h r)) (x y : Pos m r → ZMod 2) (j : Fin m) (k : Fin (h r))
    (hp : ∀ i, (stage i).val < j.succ.val → y i = x i) :
    (records (Q r) P a).mulVec x ⟨j,k⟩ -
      pastContribution stage j.succ.val ((records (Q r) P a).row ⟨j,k⟩) y =
        x (.inr (j,firstCoords r k)) :=
  (remove_offset (Q r) P a x y j k hp).trans (projection _ k)

end
end PaperMath.Calibration.Reveal
