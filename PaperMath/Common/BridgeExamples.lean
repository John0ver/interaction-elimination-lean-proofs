module

public import PaperMath.Common.BridgeFixed
public import PaperMath.Appendix.F3
public import PaperMath.Appendix.N3

/-! F.3 and N.3 use original protocols even for masked or relational records. The F.3 upper label is the chosen family of lifted checks. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson LinearStageExecution
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

theorem bounds {W : Workflow ι ρ m} {a b : ℝ} {f : Profile ι}
    (hl : ∀ q, W.Presentation.{0,0} q false → a ≤ worst q)
    (hf : f ∈ (classes W).linear) (hu : worst f ≤ b) :
    let S := classes W
    a ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ b := by
  let S := classes W
  have h q (hq : q ∈ S.ongoing) := hl q ((presented W).ongoing _ hq).some
  obtain ⟨h1,h2⟩ := S.equation_22 h ⟨f,hf⟩
  exact ⟨Fees.lower ⟨f,S.initial_ongoing (S.linear_initial hf)⟩ h,h1,h2,
    (Fees.upper (fun q hq => h q (S.initial_ongoing (S.linear_initial hq))) hf).trans hu⟩

open Cubic in
theorem cost_F3 {a : ℕ} (D : Cubic.Data a ι ρ) (C : D.job.Lifts) :
    let W := D.job
    let S := classes W
    let V := W.checkFamily C
    (W.γ * (R a:ℝ)^((2:ℝ)/3) / (4 * Real.log 7) ≤ S.ad ∧
      S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ constant * W.γ * (R a:ℝ)^((2:ℝ)/3)) ∧
    ∃ (B : LinearStageLessons.Data W.M W.stage V) (P : Strategy W (Rows W V → ZMod 2)),
      Taught W B P ∧ (B.matrix.rank:ℝ) ≤ s a ∧ worst P.fees ≤ Cubic.charge a := by
  obtain ⟨B⟩ := LinearStageLessons.exists_data D.job.M D.job.stage _ (D.job.checkFamily_legal C)
  obtain ⟨P,hP,hf⟩ := prescribed D.job B D.confidence
  have hc := D.charges C
  have hs := size_nonneg (D.job.checkFamily C)
  have hm : mass (D.job.checkFamily C) ≤ 2 * (s a:ℝ) := by
    rw [← cost_split] at hc
    linarith only [hc.2,hs]
  have hu : worst P.fees ≤ Cubic.charge a := by
    unfold Workflow.proposal at hf
    rw [OneBlock.acq,D.width,show D.job.γ = 1 from rfl,one_mul] at hf
    exact hf.trans (add_le_add hc.1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (L_pos a).le) le_rfl) le_rfl)
        (by norm_num)) D.job.wpos.le))
  dsimp only
  rw [(powers a).2]
  exact ⟨bounds (fun q => D.lower q false) hP.member (hu.trans D.upper),
    B,P,hP,by rw [B.matrix_rank]; exact hc.1,hu⟩

open Relational BCH Masked in
theorem cost_N3 {r : ℕ} {γ : ℝ} (T : Forest r (Relational.count r))
    (P : Mask m r (Fin (r-Relational.count r))) (B : Setup m r γ) :
    let W := B.job T.Q P
    let A := classes W
    small * γ * W.phi ≤ A.ad ∧ A.ad ≤ A.pre ∧ A.pre ≤ D2.feeConstant * γ * W.phi ∧
      small / 4 * γ * ((m:ℝ)*Real.sqrt r) ≤ A.ad := by
  obtain ⟨⟨h,h1,h2⟩,_,_⟩ := theorem_31 (B.job T.Q P) (B.matched_job _ _) (Or.inr (T.regime P B))
  refine ⟨h,h1,h2,?_⟩
  have he := mul_le_mul_of_nonneg_left (B.lower_phi T.Q P) (mul_nonneg small_pos.le B.positive.le)
  exact (le_of_eq (by ring)).trans (he.trans h)

end
end PaperMath.Bridge
