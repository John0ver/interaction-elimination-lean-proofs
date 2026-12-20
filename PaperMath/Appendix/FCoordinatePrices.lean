module

public import PaperMath.Common.BCHCoordinate

/-! F.46. Exact prices, pointwise coordinate fees, and the stronger coordinate-specific confidence bounds. -/
@[expose] public section
namespace PaperMath.BCH.Setup
noncomputable section
open scoped Classical
open Masked Fees FixedLesson LinearStageExecution CoordinateRecord


variable {r m : ℕ} {γ : ℝ} {κ : Type*} (B : Setup m r γ)
  {S : Finset (Fin r)} {H : Matrix κ (Fin r) (ZMod 2)}

theorem coordinate_phi (he : rowSpace H = coordinateSpace (S : Set (Fin r))) :
    (B.coordJob H).phi = (m:ℝ) *
      (((r-S.card:ℕ):ℝ) + geometricF (⊤ : Submodule (ZMod 2) (Fin S.card → ZMod 2))) := by
  have hv := (repeated_values (row_eq S) (CoordinateRecord.independent S) (0 : Mask m r S)).2
  change workflowPhi (records H (0 : Mask m r κ)) stage = _
  unfold workflowPhi at hv ⊢
  rwa [unmasked_span he]

/-- F.46 on every true word, before taking any supremum. -/
theorem coordinate_world (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (f : Profile (Pos m r)) (b : Bool) (T : (B.coordJob H).Presentation f b)
    (x : Pos m r → ZMod 2) :
    let W := B.coordJob H
    let k := (m:ℝ) * ((r-S.card:ℕ):ℝ)
    7 * W.w * W.L / (16 * Real.log 7) * k ≤ f x b ∧
    7 * W.w * W.L / (16 * Real.log 7) * k =
      7 * γ * Real.log 2 / (16 * Real.log 7) * k := by
  intro W k
  have h := T.coordinate (repeated_reads he) (small_risk B.blocks B.pos) x
  rw [card,repeated_card,← Nat.mul_sub,Nat.cast_mul] at h
  refine ⟨h,?_⟩
  have hL : W.w * W.L = γ * Real.log 2 := by
    change γ * price m r * L m r = _
    rw [mul_assoc,price_eq B.blocks B.pos]
  rw [mul_assoc 7 W.w,hL,mul_assoc 7 γ]

theorem coordinate_conditions (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (hh : 2 * S.card ≤ r) :
    let W := B.coordJob H
    W.residual = (m:ℝ) * ((r-S.card:ℕ):ℝ) ∧
    W.phi ≤ ((m*r:ℕ):ℝ) ∧ W.phi ≤ 2 * W.residual ∧
    2 * W.residual ≤ W.L + 2 * W.residual ∧
    W.proposal / (16 * W.phi) ≤ Real.log ((r:ℝ)+1) / 8 ∧
    Real.log ((r:ℝ)+1) / 8 ≤ W.L := by
  intro W
  have h0 : W.residual = (m:ℝ) * ((r-S.card:ℕ):ℝ) := unmasked_residual he
  have h1 : W.phi ≤ (Fintype.card (Pos m r):ℝ) := workflowPhi_le_card _ _
  rw [card] at h1
  have h2 : (r:ℝ) ≤ 2 * ((r-S.card:ℕ):ℝ) := by exact_mod_cast (by omega : r ≤ 2*(r-S.card))
  have h3 : W.residual ≤ W.phi := by
    rw [h0,show W.phi = _ from coordinate_phi B he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (geometricF_nonneg _))
      (Nat.cast_nonneg _)
  have h4 : (m:ℝ) * r ≤ 2 * W.residual := by
    rw [h0]
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)]
  have h5 : Real.log ((r:ℝ)+1) ≤ W.L := by
    apply le_trans _ (log_bound B.blocks B.pos)
    apply Real.log_le_log (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left r B.blocks)) _
  have hl : 0 ≤ Real.log ((r:ℝ)+1) := Real.log_nonneg (by simp)
  refine ⟨h0,h1,by rw [Nat.cast_mul] at h1; exact h1.trans h4,
    by linarith only [hl,h5],?_,by linarith only [hl,h5]⟩
  have hp := W.phi_pos
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [show W.proposal = acq m r from B.proposal_eq H 0]
  unfold acq
  linarith only [mul_le_mul_of_nonneg_right (h4.trans
    (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2))) hl]

end
end PaperMath.BCH.Setup
