module

public import PaperMath.Common.CalibrationThreshold
public import PaperMath.Common.CalibrationPlan

/-! The calibrated experiment with an arbitrary earlier-block mask and
an arbitrary column of coefficients for the first bit. -/
@[expose] public section
namespace PaperMath.Calibration
noncomputable section
open Fees FixedLesson LinearStageExecution
open scoped Classical
variable {m r h : ℕ} {γ : ℝ} (B : BCH.Setup m r γ)
    (M : Matrix (Fin h) (Fin r) (ZMod 2)) (Q : Mask m r h) (a : Coeff m h)

def job : Workflow (Pos m r) (Rows m h) (m+1) where
  M := records M Q a
  stage := stage
  nonempty j := by
    cases j using Fin.cases with
    | zero => rw [first_width]
    | succ j => rw [width]; exact B.pos
  large := by rw [card]; have := B.large; omega
  p _ := 1/4
  noise _ := by norm_num
  δ := BCH.risk (m+1) r
  δpos := BCH.risk_pos _ _
  w := γ * BCH.price (m+1) r
  wpos := mul_pos B.positive (BCH.price_pos (Nat.succ_pos _) B.pos)
  γ := γ
  γpos := B.positive

theorem matched : (job B M Q a).Matched := by
  have ht := BCH.matched (m := m+1) (Nat.succ_pos _) B.pos
  change γ/2 ≤ γ * BCH.price (m+1) r * BCH.L (m+1) r ∧
    γ * BCH.price (m+1) r * BCH.L (m+1) r ≤ 2 * γ
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ht.1 B.positive.le,
    mul_le_mul_of_nonneg_left ht.2 B.positive.le]

theorem log_job : Real.log ((Fintype.card (Pos m r):ℝ)+1) ≤ (job B M Q a).L := by
  rw [card]
  exact (price_bounds _ B.pos).2.2.2

theorem job_U : (job B M Q a).uSum = 1 + (m:ℝ)*residualScale r := residual_sum _ _

theorem job_P : (job B M Q a).proposal = P m r := acq _ _

variable (hi : LinearIndependent (ZMod 2) M.row)
include hi

theorem job_d : (job B M Q a).d = 1 + (m:ℝ)*((r-h:ℕ):ℝ) := by
  change deficiency (records M Q a) = _
  rw [deficiency,nullity M Q a hi,Nat.cast_add,Nat.cast_one,Nat.cast_mul]

theorem lower_phi : (m:ℝ) * Real.sqrt r / 4 ≤ (job B M Q a).phi := by
  have ht : Real.sqrt r / 4 ≤ geometricF (rowSpace M) := by
    simpa using sqrt_quarter_le_geometricF (rowSpace M) (by simpa using B.pos)
  change _ ≤ workflowPhi (records M Q a) stage
  rw [phi M Q a hi,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem branch (hu : (job B M Q a).phi ≤ L m r + 2 * (job B M Q a).residual) :
    GeometricConfidenceBranch (Fintype.card (Pos m r)) (job B M Q a).phi
      (job B M Q a).proposal (job B M Q a).residual (job B M Q a).L := by
  obtain ⟨h1,h2,h3⟩ := appendix_F47 B.blocks B.pos (lower_phi B M Q a hi)
  have hl : Λ m r ≤ L m r :=
    (le_mul_of_one_le_left (BCH.scale_nonneg _ _) (show (1:ℝ) ≤ 32 by norm_num)).trans
      (price_bounds _ B.pos).1
  refine ⟨max_le (log_job B M Q a) ?_,hu⟩
  rw [job_P]
  exact h1.trans (h2.trans (h3.trans hl))

theorem regime_of_psi (hu : (job B M Q a).psi ≤ L m r) : (job B M Q a).Regime := by
  apply Or.inr
  apply branch B M Q a hi
  exact ((job B M Q a).phi_le_psi.trans hu).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (workflowTker_nonneg _ _)))

end
end PaperMath.Calibration
