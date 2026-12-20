module

public import PaperMath.Common.CompleteLinear
public import PaperMath.Common.GraphJob

/-! L.38–L.40. Apply the all-confidence stopped-prefix comparison to the original record itself. There is no assumption of an initial-only encoding. The scaled actual world counts are feasible simultaneously for all kernel displacements. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees Observation MeasureTheory
variable {W : Workflow (Fin r) (Fin n) 1} {f : Profile (Fin r)} {b : Bool}
  (Z : W.Presentation f b)

theorem actual_kernel (x v : Bits r) (hv : W.M.mulVec v = 0) (hn : v ≠ 0) :
    (∫ z in Z.X.G x 0, (1/7:ℝ) ^ (∑ i ∈ differingCoordinates 0 v,
      Z.C.queries x z i) ∂Z.X.μ) ≤ W.δ := by
  rw [← Z.matrix_eq] at hv
  exact Z.C.appendix_J38 Z.X.M Z.X.full_record_bits Z.reliable x v hv hn

theorem kernel_jensen (he : W.δ ≤ 1/8) (x v : Bits r)
    (hv : W.M.mulVec v = 0) (hn : v ≠ 0) :
    let u := Z.X.μ.real (Z.X.G x 0)
    W.L/2 ≤ 7/8 * (W.L - Real.log (8/7)) ∧
    7/8 * (W.L - Real.log (8/7)) ≤ u * Real.log (u/W.δ) ∧
    u * Real.log (u/W.δ) ≤ Real.log 7 * ∑ i ∈ differingCoordinates 0 v, Z.C.meanQueries x i := by
  rw [← Z.matrix_eq] at hv
  have h := confidence_eighth W.δpos he (Z.X.success_mass Z.reliable x 0 le_rfl)
  exact ⟨h.1,h.2,(Z.C.appendix_J39 Z.X.M Z.X.full_record_bits W.wpos W.γpos Z.budget
    W.δpos he Z.reliable x v hv hn).2⟩

theorem kernel_feasible (he : W.δ ≤ 1/8) (x : Bits r) :
    IsCertificate 0 (LinearMap.ker W.M.mulVecLin : Set (Bits r))
      (fun i => (2*Real.log 7/W.L) * Z.C.meanQueries x i) := by
  have h := Z.C.label_certificate Z.X.M Z.X.full_record_bits W.wpos W.γpos Z.budget
    W.δpos he Z.reliable x
  rw [Z.matrix_eq,orthogonal_rowSpace] at h
  exact h

theorem kernel_world (he : W.δ ≤ 1/8) (x : Bits r) :
    W.γ*Z.C.meanPaid x + W.w*W.L/(2*Real.log 7) * mass W.M ≤ worst f := by
  have hL : 0 < W.L := by linarith [show 2 ≤ W.L from Acquisition.log_eight W.δpos he]
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have h : mass W.M ≤ _ := tau_le_certificate (kernel_feasible Z he x)
  rw [certificateMass,← Finset.mul_sum,div_mul_eq_mul_div,le_div_iff₀ hL] at h
  apply le_trans _ (Z.C.budget_split W.wpos W.γpos Z.budget x)
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h W.wpos.le]

include Z in
theorem kernel_price (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w*W.L) :
    W.γ*mass W.M/(4*Real.log 7) ≤ W.w*W.L/(2*Real.log 7) * mass W.M ∧
    W.w*W.L/(2*Real.log 7) * mass W.M ≤ worst f := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hm : 0 ≤ mass W.M := tau_nonneg _ _
  have hf := kernel_world Z he 0
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ 2*Real.log 7)) hm)
    exact le_of_eq (by ring)
  · exact (le_add_of_nonneg_left (mul_nonneg W.γpos.le (Z.C.meanPaid_nonneg 0))).trans hf

end
end PaperMath.Graph
