module

public import PaperMath.Common.GraphBlockGeometry
public import PaperMath.Common.CalibrationJob

/-! L.21–L.22. Use the total width to set risk and price, while the kernel estimates retain the individual block width. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees FixedLesson LinearStageExecution
open Calibration (N)
variable {m : ℕ} {γ : ℝ} (F : Family m r)

include F in
theorem Family.width_le : r ≤ N m r :=
  (Nat.le_mul_of_pos_left _ F.positive).trans (Nat.le_add_left _ _)

include F in
theorem Family.large : 16 ≤ N m r := F.width.trans F.width_le

include F in
theorem Family.total_pos : 1 ≤ N m r := F.pos.trans F.width_le

include F in
theorem Family.ell_le : BCH.ell r ≤ BCH.ell (N m r) :=
  Nat.clog_mono_right 2 (Nat.succ_le_succ F.width_le)

def Family.job (hγ : 0 < γ) : Workflow (World m r) F.record.Rows (m+1) where
  M := F.record.records
  stage := time m r
  nonempty j := by
    cases j using Fin.cases with
    | zero => exact Calibration.first_width.ge
    | succ j => exact F.pos.trans (Calibration.width j).ge
  large := by rw [Calibration.card]; exact F.large
  p _ := 1/4
  noise _ := by norm_num
  δ := risk (N m r)
  δpos := risk_pos _
  w := γ * price (N m r)
  wpos := mul_pos hγ (price_pos F.total_pos)
  γ := γ
  γpos := hγ

theorem Family.matched (hγ : 0 < γ) : (F.job hγ).Matched := Graph.matched F.total_pos hγ

theorem Family.log (hγ : 0 < γ) :
    Real.log ((Fintype.card (World m r):ℝ)+1) ≤ (F.job hγ).L := by
  rw [Calibration.card]
  exact L_log F.total_pos

theorem Family.phi_pos : 0 < F.phi :=
  lt_of_lt_of_le (by linarith [(calibrated_compare m F.pos).1] :
    0 < calibrated m r/20) (F.scale_bounds.1.trans F.geometry.1)

theorem Family.residual_bound : (N m r:ℝ) ≤ 40*BCH.ell (N m r)*F.phi := by
  have hr := F.pos
  have ha : (0:ℝ) < BCH.ell r := Nat.cast_pos.mpr (BCH.ell_pos hr)
  have hu : (1:ℝ) ≤ (m:ℝ)*r := by exact_mod_cast (Nat.mul_pos F.positive hr)
  have he : (m:ℝ)*r / (20*BCH.ell r) ≤ F.phi := by
    apply le_trans _ (F.mass_bounds.1.trans F.geometry.1)
    unfold unitCost
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact le_of_eq (by ring)
  have hb := (div_le_iff₀ (by positivity)).mp he
  have hx : (BCH.ell r:ℝ) ≤ BCH.ell (N m r) := by exact_mod_cast F.ell_le
  rw [show (N m r:ℝ) = 1+(m:ℝ)*r by simp [N]]
  linarith only [hu,hb,mul_le_mul_of_nonneg_right hx F.phi_pos.le]

include F in
theorem Family.proposal_le : Calibration.P m r ≤ (N m r:ℝ) * Real.log ((N m r:ℝ)+1) := by
  have h1 : (r:ℝ) ≤ (N m r:ℝ) := by exact_mod_cast F.width_le
  have h2 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast F.pos
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by linarith : (2:ℝ) ≤ (N m r:ℝ)+1)
  have hr := Real.log_le_log (by positivity : (0:ℝ) < (r:ℝ)+1)
    (by linarith : (r:ℝ)+1 ≤ (N m r:ℝ)+1)
  have hsum := add_le_add hl (mul_le_mul_of_nonneg_left hr
    (show 0 ≤ (m:ℝ)*r by positivity))
  unfold Calibration.P BCH.acq
  calc
    _ = Real.log 2 + (m:ℝ)*r * Real.log ((r:ℝ)+1) := by ring
    _ ≤ _ := hsum
    _ = _ := by simp only [N,Nat.cast_add,Nat.cast_mul,Nat.cast_one]; ring

theorem Family.proposal :
    Calibration.P m r ≤ (N m r:ℝ)*BCH.ell (N m r)*Real.log 2 ∧
    (N m r:ℝ)*BCH.ell (N m r)*Real.log 2 ≤ 16 * L (N m r) * F.phi := by
  constructor
  · rw [mul_assoc]
    exact F.proposal_le.trans (mul_le_mul_of_nonneg_left (log_le_ell _) (by positivity))
  · have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have hp := F.phi_pos
    rw [L_eq]
    linarith only [mul_le_mul_of_nonneg_right F.residual_bound
      (show 0 ≤ (BCH.ell (N m r):ℝ)*Real.log 2 by positivity),
      show 0 ≤ (BCH.ell (N m r):ℝ)^2*Real.log 2*F.phi by positivity]

theorem Family.branch (hγ : 0 < γ) :
    let W := F.job hγ
    GeometricConfidenceBranch (Fintype.card (World m r)) W.phi W.proposal W.residual W.L := by
  change GeometricConfidenceBranch (Fintype.card (World m r))
    (workflowPhi F.record.records (time m r)) (RankSums.P (stageWidth (time m r)))
    (workflowTker F.record.records (time m r)) (L (N m r))
  rw [F.total_phi,F.total_residual,Calibration.acq,Calibration.card]
  refine ⟨max_le (L_log F.total_pos) ?_,?_⟩
  · have hp := F.phi_pos
    rw [div_le_iff₀ (by positivity)]
    have hle := F.proposal.1.trans F.proposal.2
    change Calibration.P m r ≤ _
    linarith only [hle]
  · obtain ⟨_,h1,h2,h3⟩ := F.geometry
    linarith only [h1,h2,h3,L_pos F.total_pos]

theorem Family.access (hγ : 0 < γ) : (F.job hγ).Access (16*calibrated m r) := by
  apply (F.job hγ).access_of_regime (F.matched hγ) (Or.inr (F.branch hγ))
  change workflowG F.record.records (time m r) ≤ _
  rw [F.total_psi]
  obtain ⟨_,_,h1,h2⟩ := F.geometry
  linarith only [h1,h2,F.scale_bounds.2]

end
end PaperMath.Graph
