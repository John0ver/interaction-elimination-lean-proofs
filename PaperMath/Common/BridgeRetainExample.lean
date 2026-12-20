module

public import PaperMath.Common.BridgeRetainBoundary
public import PaperMath.Common.BridgeNoLesson
public import PaperMath.Common.OneBlock

/-! A one-block workflow satisfying all hypotheses of B.3 tests the scope of the threshold preceding M.4. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter RetainedAccounting FiniteConditioning Fees Observation SignatureCounting Interactive


namespace Retention



namespace Boundary

def sample : Workflow (Fin 16) (Fin 16) 1 where
  M := 1
  stage _ := 0
  nonempty j := by rw [OneBlock.width]; simp
  large := by simp
  p _ := 1/4
  noise _ := by constructor <;> norm_num
  δ := risk
  δpos := by norm_num [risk]
  w := 1/16
  wpos := by norm_num
  γ := 1
  γpos := by norm_num

theorem matched : sample.Matched := by
  change (1:ℝ)/2 ≤ 1/16 * Real.log (1/risk) ∧ 1/16 * Real.log (1/risk) ≤ 2 * 1
  constructor <;> linarith [risk_bounds.1,risk_bounds.2]

theorem zero_kernel : workflowTker sample.M sample.stage = 0 := by
  rw [OneBlock.tker,orthogonal_rowSpace]
  have h : (LinearMap.ker sample.M.mulVecLin : Set (Fin 16 → ZMod 2)) = {0} := by
    ext x
    change (1 : Matrix (Fin 16) (Fin 16) (ZMod 2)).mulVec x = 0 ↔ x = 0
    rw [Matrix.one_mulVec]
  rw [h]
  exact tau_singleton _

theorem log_size : Real.log ((Fintype.card (Fin 16):ℝ)+1) ≤ sample.L := by
  apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
  simpa using (show (16:ℝ) ≤ sample.L from risk_bounds.1)

theorem assumptions :
    sample.phi ≤ sample.L + 2 * workflowTker sample.M sample.stage ∧
    workflowTker sample.M sample.stage < sample.phi/4 := by
  rw [zero_kernel,mul_zero,add_zero]
  refine ⟨(workflowPhi_le_card _ _).trans ?_,by linarith [sample.phi_pos]⟩
  simpa using (show (16:ℝ) ≤ sample.L from risk_bounds.1)

/-- This workflow admits genuine reliable protocols. In fact every
finite worst fee in the ongoing class gives the reverse inequality. -/
theorem witness :
    (classes sample).ongoing.Nonempty ∧ sample.Matched ∧
    Real.log ((Fintype.card (Fin 16):ℝ)+1) ≤ sample.L ∧
    sample.phi ≤ sample.L + 2 * workflowTker sample.M sample.stage ∧
    workflowTker sample.M sample.stage < sample.phi/4 ∧
    ∀ f ∈ (classes sample).ongoing,
      let k := worst f / sample.γ
      sample.phi / 2^14 ≤ k ∧
      height (threshold (countBound (cutoff k) 1)) sample.δ < sample.L/(2*Real.log 7) := by
  refine ⟨(available sample (by norm_num [sample,risk])).2.2,matched,log_size,
    assumptions.1,assumptions.2,?_⟩
  intro f hf k
  obtain ⟨P⟩ := (presented sample).ongoing f hf
  have hi : (P.X.stage 0).val = 0 := by rw [P.stage_eq]; rfl
  obtain ⟨ha,hb⟩ := P.C.appendix_B19 sample.wpos sample.γpos P.budget sample.δpos
    (log_seventeen_le sample.large log_size) P.reliable matched.1 0 hi
  have hk : 1/16 < k := hb.trans_le ha
  have hu : sample.phi ≤ 16 := by simpa using workflowPhi_le_card sample.M sample.stage
  exact ⟨by linarith, reversed hk 1⟩

end Boundary
end Retention

end
end PaperMath.Bridge
