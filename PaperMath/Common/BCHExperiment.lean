module

public import PaperMath.Common.BCHMaskedGeometry
public import PaperMath.Common.BCHPrices

/-! Uniform block experiments at the matched dyadic prices of F.2.
Both the coordinate and parity-check matrices use this same workflow. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open Masked Fees FixedLesson LinearStageExecution
open scoped Classical
variable {m r : ℕ} {κ : Type*} {γ : ℝ}

structure Setup (m r : ℕ) (γ : ℝ) : Prop where
  blocks : 1 ≤ m
  wide : 16 ≤ r
  positive : 0 < γ

namespace Setup
variable (B : Setup m r γ)
include B

theorem pos : 1 ≤ r := le_trans (by decide) B.wide
theorem large : 16 ≤ m*r := B.wide.trans (Nat.le_mul_of_pos_left _ B.blocks)

omit B in
def job (B : Setup m r γ) (H : Matrix κ (Fin r) (ZMod 2)) (P : Mask m r κ) :
    Workflow (Pos m r) (Rows m κ) m where
  M := records H P
  stage := stage
  nonempty j := by rw [width]; exact B.pos
  large := by rw [card]; exact B.large
  p _ := 1/4
  noise _ := by norm_num
  δ := risk m r
  δpos := risk_pos _ _
  w := γ * price m r
  wpos := mul_pos B.positive (price_pos B.blocks B.pos)
  γ := γ
  γpos := B.positive

variable (H : Matrix κ (Fin r) (ZMod 2)) (P : Mask m r κ)

theorem matched_job : (B.job H P).Matched := by
  have ht := matched B.blocks B.pos
  change γ/2 ≤ γ * price m r * L m r ∧ γ * price m r * L m r ≤ 2 * γ
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ht.1 B.positive.le,
    mul_le_mul_of_nonneg_left ht.2 B.positive.le]

theorem log_job : 8 * Real.log ((Fintype.card (Pos m r):ℝ)+1) ≤ (B.job H P).L := by
  rw [card]
  change _ ≤ L m r
  linarith only [large_log B.blocks B.pos, Real.log_nonneg
    (show (1:ℝ) ≤ ((m*r:ℕ):ℝ)+1 by exact le_add_of_nonneg_left (Nat.cast_nonneg _))]

theorem lower_phi : (m:ℝ) * Real.sqrt r / 4 ≤ (B.job H P).phi := by
  have h (j : Fin m) := sqrt_quarter_le_geometricF (space (records H P) stage j)
    (B.job H P |>.nonempty j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  have he (j : Fin m) : Fintype.card (Block r j) = r := width j
  change (∑ j, Real.sqrt (Fintype.card (Block r j):ℝ) / 4) ≤ (B.job H P).phi at hsum
  simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc] using hsum

theorem proposal_eq : (B.job H P).proposal = acq m r := uniform_P

theorem branch (hu : (B.job H P).phi ≤ L m r + 2 * (B.job H P).residual) :
    GeometricConfidenceBranch (Fintype.card (Pos m r)) (B.job H P).phi
      (B.job H P).proposal (B.job H P).residual (B.job H P).L := by
  obtain ⟨h1,h2,h3⟩ := appendix_F43 B.blocks B.pos (B.lower_phi H P)
  rw [card,B.proposal_eq]
  exact ⟨max_le (log_bound B.blocks B.pos) (h1.trans (h2.trans h3)),hu⟩

theorem scale_le : 4 * (m:ℝ) * residualScale r ≤ L m r := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := one_le_logb_two_succ B.pos
  have h : Real.sqrt (Real.logb 2 ((r:ℝ)+1)) ≤ 8 * Real.log ((r:ℝ)+1) := by
    have hle := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h1,
      le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)⟩
    apply hle.trans
    rw [Real.logb,div_le_iff₀ h2]
    have hn : 0 ≤ Real.log ((r:ℝ)+1) := Real.log_nonneg (by simp)
    linarith only [mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le hn,hn]
  apply le_trans _ (appendix_F42 m B.pos).1
  rw [residualScale,Real.sqrt_mul (Nat.cast_nonneg _),scale]
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ (m:ℝ) * Real.sqrt r by positivity)]

variable (C : Code r) (Q : Mask m r (Fin C.h))

theorem coded_branch :
    GeometricConfidenceBranch (Fintype.card (Pos m r)) (B.job C.H Q).phi
      (B.job C.H Q).proposal (B.job C.H Q).residual (B.job C.H Q).L := by
  obtain ⟨_,h1,h2,h3⟩ := C.appendix_F41 Q B.pos
  apply B.branch
  exact (((h1.trans h2).trans h3).trans B.scale_le).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (workflowTker_nonneg _ _)))

theorem coded_regime : (B.job C.H Q).Regime := Or.inr (B.coded_branch C Q)

theorem coded_access : (B.job C.H Q).Access ((m:ℝ) * residualScale r) := by
  apply Fees.Workflow.access_of_regime _ (B.matched_job _ _) (B.coded_regime C Q)
  rw [← mul_assoc]
  obtain ⟨_,_,h2,h3⟩ := C.appendix_F41 Q B.pos
  exact h2.trans h3

end Setup
end
end PaperMath.BCH
