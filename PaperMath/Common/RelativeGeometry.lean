module

public import PaperMath.Common.RelativeRecord
public import PaperMath.Common.BCHAsymptotic
public import PaperMath.Common.FixedPerformance

/-! F.8–F.12 and F.22. The actual rank deficiency is one. All m+1 blocks have the same width r+1. These successor parameters index all positive sizes, including a single block. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH Fees FixedLesson
variable {m r : ℕ}

def job (m : ℕ) (hr : 16 ≤ r+1) :
    Workflow (World m r) (Other (anchor m r)) (m+1) where
  M := A m r
  stage := time m r
  nonempty _ := by rw [time,width]; omega
  large := by
    change 16 ≤ Fintype.card (Pos (m+1) (r+1))
    rw [Masked.card]
    exact hr.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  p _ := 1/4
  noise _ := by norm_num
  δ := risk (m+1) (r+1)
  δpos := risk_pos _ _
  w := price (m+1) (r+1)
  wpos := price_pos (Nat.succ_pos _) (Nat.succ_pos _)
  γ := 1
  γpos := zero_lt_one

variable (m : ℕ) (hr : 16 ≤ r+1)

theorem deficiency_eq : (job m hr).d = 1 := by
  change ((Fintype.card (World m r) - (A m r).rank:ℕ):ℝ) = 1
  rw [null,Nat.cast_one]

theorem u_eq : (job m hr).uSum = ((m+1:ℕ):ℝ) * residualScale (r+1) := uniform_U

theorem phi_lower :
    ((m+1:ℕ):ℝ) * Real.sqrt (r+1:ℕ) / 4 ≤ (job m hr).phi := by
  have h (j : Fin (m+1)) := sqrt_quarter_le_geometricF (K j r) ((job m hr).nonempty j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  have he (j : Fin (m+1)) : Fintype.card (Block (r+1) j) = r+1 := width j
  change (∑ j : Fin (m+1), Real.sqrt (Fintype.card (Block (r+1) j):ℝ) / 4) ≤
    (job m hr).phi at hsum
  simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc] using hsum

theorem psi_upper :
    (job m hr).psi ≤ 1 + 4 * (job m hr).uSum := by
  let W := job m hr
  obtain ⟨D⟩ := W.family_exists
  have h : W.psi ≤ W.d + 4 * W.uSum :=
    (objective_lower W.M W.stage (W.checkFamily D) (W.checkFamily_legal D)).trans
      (W.checkFamily_cost D)
  rw [show W.d = 1 from deficiency_eq m hr] at h
  exact h

theorem complete_le (j : Fin (m+1)) (r : ℕ) :
    geometricG (⊤ : Submodule (ZMod 2) (Fin (r+1) → ZMod 2)) ≤ geometricG (K j r) := by
  have ht := geometricG_coordinateEquiv (coord (r+1) j).symm
    (⊤ : Submodule (ZMod 2) (Fin (r+1) → ZMod 2))
  rw [Submodule.map_top,LinearEquiv.range] at ht
  rw [← ht]
  exact geometricG_le (V := optimalSubspace (K j r)) le_top

theorem packing :
    (job m hr).uSum / 128 ≤ ((m+1:ℕ):ℝ) *
      geometricG (⊤ : Submodule (ZMod 2) (Fin (r+1) → ZMod 2)) ∧
    ((m+1:ℕ):ℝ) * geometricG (⊤ : Submodule (ZMod 2) (Fin (r+1) → ZMod 2)) ≤
      (job m hr).psi := by
  constructor
  · rw [u_eq]
    have h := geometricG_packing_lower (⊤ : Submodule (ZMod 2) (Fin (r+1) → ZMod 2))
    rw [Fintype.card_fin] at h
    unfold residualScale
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (m+1))]
  · have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => complete_le m j r
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    exact ht

theorem geometry :
    ((m+1:ℕ):ℝ) * Real.sqrt (r+1:ℕ) / 4 ≤ (job m hr).phi ∧
    (job m hr).phi ≤ (job m hr).psi ∧
    (job m hr).psi ≤ 1 + 4 * (job m hr).uSum :=
  ⟨phi_lower m hr,(job m hr).phi_le_psi,psi_upper m hr⟩

end
end PaperMath.Relative
