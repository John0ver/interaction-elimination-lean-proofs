module

public import PaperMath.Common.BridgeFixed
public import PaperMath.Common.ExactCertificate

/-! K.10–K.11. A common rational certificate for all roots of each lifted affine fiber, with its actual mass and the exact rank of the transmitted labels. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson LinearStageExecution


namespace ResidualLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
    {V : Spaces W.stage}

/-- A public rational vector is fixed for each current kernel, before the
initial record, offsets and any subsequent observations are known. -/
structure Weights (W : Workflow ι ρ m) (V : Spaces W.stage) where
  legal : ∀ j, V j ≤ space W.M W.stage j
  q : ∀ j, W.widthIndex j → ℚ
  cert : ∀ j, (fun i => (q j i : ℝ)) ∈ cappedCertificateSet 0
    (orthogonal (V j) : Set (W.widthIndex j → ZMod 2))
  cost : ∀ j, certificateMass (fun i => (q j i : ℝ)) = stageTau W.M W.stage j V
  block : ∀ j, (Module.finrank (ZMod 2) (V j) : ℝ) + certificateMass (fun i => (q j i : ℝ)) ≤
    tau 0 (orthogonal (space W.M W.stage j) : Set (W.widthIndex j → ZMod 2)) +
      3 * residualScale (stageWidth W.stage j)

theorem choose_weights (W : Workflow ι ρ m) :
    ∃ V : Spaces W.stage, Nonempty (Weights W V) := by
  obtain ⟨V,hV⟩ := W.rational_family
  choose q hq he _ using fun j => RationalVertex.exact_optimum 0
    (orthogonal (V j) : Set (W.widthIndex j → ZMod 2))
  refine ⟨V,⟨⟨fun j => (hV j).1,q,hq,he,?_⟩⟩⟩
  intro j
  obtain ⟨a,_,ha,hc⟩ := (hV j).2
  rw [he]
  exact (add_le_add le_rfl (tau_le_certificate ha)).trans hc

variable (A : Weights W V)
abbrev Weights.vector (A : Weights W V) (j : Fin m) : W.widthIndex j → ℝ :=
  fun i => A.q j i

theorem Weights.rational (A : Weights W V) : W.RationalChecks V := by
  intro j
  refine ⟨A.legal j,A.q j,?_,(A.cert j).1,A.block j⟩
  intro i
  have hlo : (0:ℝ) ≤ (A.q j i : ℝ) := (A.cert j).1.1 i
  have hhi : (A.q j i : ℝ) ≤ (1:ℝ) := (A.cert j).2 i
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

theorem sum_weights : (∑ j, certificateMass (A.vector j)) = mass V :=
  Finset.sum_congr rfl (fun j _ => A.cost j)

theorem appendix_K11 :
    (∑ j, ((Module.finrank (ZMod 2) (V j) : ℝ) + certificateMass (A.vector j))) ≤
      W.residual + 3 * W.uSum := by
  unfold Workflow.residual workflowTker Workflow.uSum U
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => A.block j

theorem rank_sum (D : LinearStageLessons.Data W.M W.stage V) :
    LinearIndependent (ZMod 2) D.matrix.row ∧ rowSpace D.matrix ≤ rowSpace W.M ∧
    (D.matrix.rank : ℝ) = size V ∧
    (D.matrix.rank : ℝ) + (∑ j, certificateMass (A.vector j)) ≤ W.residual + 3 * W.uSum := by
  refine ⟨D.matrix_independent,D.matrix_legal,by rw [D.matrix_rank]; rfl,?_⟩
  rw [D.matrix_rank,Nat.cast_sum,← Finset.sum_add_distrib]
  exact appendix_K11 A

theorem translated (D : LinearStageLessons.Data W.M W.stage V)
    (j : Fin m) (label y z) (hz : z ∈ D.cell j label y) :
    IsCertificate z (D.cell j label y) (A.vector j) ∧
    (∀ i, A.vector j i ≤ 1) ∧ certificateMass (A.vector j) = tau z (D.cell j label y) := by
  refine ⟨?_,(A.cert j).2,(A.cost j).trans (D.cell_tau j label y hz).symm⟩
  have h : D.cell j label y = (fun v => v + z) ''
      (orthogonal (V j) : Set (W.widthIndex j → ZMod 2)) := by
    have e : rowSpace (D.currentMatrix j) = V j := D.span_eq j
    rw [← e,orthogonal_rowSpace]
    exact LinearStageLessons.fiber_eq_translated_kernel (D.currentMatrix j) hz
  rw [h]
  simpa only [zero_add] using (certificate_translate_iff (0 : W.widthIndex j → ZMod 2)
    z (orthogonal (V j) : Set (W.widthIndex j → ZMod 2)) (A.vector j)).mpr (A.cert j).1

end ResidualLesson

end
end PaperMath.Bridge
