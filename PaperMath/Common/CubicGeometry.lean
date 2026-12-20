module

public import PaperMath.Common.CubicLimits
public import PaperMath.Common.OneBlock
public import PaperMath.Appendix.F2

/-! F.48–F.53 on the actual single-block instance. Any representation
of the prescribed coordinate span is allowed, including redundant rows. -/
@[expose] public section
namespace PaperMath.Cubic
noncomputable section
open Fees FixedLesson LinearStageExecution CoordinateRecord
open scoped Classical
variable {a : ℕ} {ι ρ : Type*} [Fintype ι]

structure Data (a : ℕ) (ι ρ : Type*) [Fintype ι] where
  high : 10 ≤ a
  width : Fintype.card ι = R a
  S : Finset ι
  size : S.card = h a
  H : Matrix ρ ι (ZMod 2)
  span : rowSpace H = coordinateSpace (S : Set ι)

theorem exists_data (ha : 10 ≤ a) :
    ∃ S : Finset (Fin (R a)), ∃ D : Data a (Fin (R a)) S,
      D.S = S ∧ D.H = revelation S ∧ LinearIndependent (ZMod 2) D.H.row := by
  obtain ⟨S,hs⟩ := BCH.coordinates (show h a ≤ R a from Nat.sub_le _ _)
  exact ⟨S,⟨ha,Fintype.card_fin _,S,hs,revelation S,row_eq _⟩,rfl,rfl,independent _⟩

namespace Data
variable (D : Data a ι ρ)

def job : Workflow ι ρ 1 where
  M := D.H
  stage := fun _ => 0
  nonempty j := by rw [OneBlock.width,D.width]; exact R_pos a
  large := D.width.symm ▸ large D.high
  p := fun _ => 1/4
  noise _ := by norm_num
  δ := δ a
  δpos := risk_pos a
  w := w a
  wpos := w_pos a
  γ := 1
  γpos := zero_lt_one

theorem card_S : Nat.card (D.S : Set ι) = h a := by
  change Nat.card D.S = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,D.size]

theorem rank [Fintype ρ] : D.H.rank = h a :=
  (rank_of_span D.span).trans D.size

theorem split :
    let V := (⊤ : Submodule (ZMod 2) (Fin (h a) → ZMod 2))
    D.job.residual = (s a:ℝ) ∧ D.job.phi = (s a:ℝ) + geometricF V ∧
    D.job.psi = (s a:ℝ) + geometricG V := by
  dsimp only
  rw [Workflow.residual,Workflow.phi,Workflow.psi,OneBlock.phi,OneBlock.psi,
    OneBlock.tker,show D.job.M = D.H from rfl,D.span]
  have hs := D.card_S
  generalize (D.S : Set ι) = U at hs ⊢
  have hc : Fintype.card U = h a := (Nat.card_eq_fintype_card.symm).trans hs
  rw [coordinate_tau,proposition_4_2,appendix_F51,D.width,hc,missing]
  exact ⟨rfl,rfl,rfl⟩

theorem bounds :
    (s a:ℝ) ≤ D.job.phi ∧ D.job.phi ≤ D.job.psi ∧ D.job.psi ≤ 2 * (s a:ℝ) := by
  obtain ⟨_,hf,hg⟩ := D.split
  obtain ⟨hfg,h1,h2⟩ := appendix_F52 D.high
  rw [hf,hg]
  exact ⟨le_add_of_nonneg_right (geometricF_nonneg _),add_le_add le_rfl hfg,
    by linarith only [h1,h2]⟩

theorem price : D.job.w * D.job.L = Real.log 2 := price_eq a

theorem matched : D.job.Matched := by
  unfold Workflow.Matched
  rw [D.price,show D.job.γ = 1 from rfl]
  constructor <;> linarith [two_thirds_lt_log_two,Real.log_two_lt_d9]

theorem acq : D.job.proposal = (R a:ℝ) * Real.log ((R a:ℝ)+1) := by
  rw [Workflow.proposal,OneBlock.acq,D.width]

theorem confidence : Real.log ((Fintype.card ι:ℝ)+1) ≤ D.job.L := by
  rw [D.width]; exact log_bound D.high

theorem small_proposal : D.job.proposal ≤ 16 * D.job.L * (s a:ℝ) := by
  rw [D.acq]
  obtain ⟨h1,h2,h3⟩ := appendix_F53 D.high le_rfl
  exact h1.le.trans (h2.trans h3)

theorem branch :
    GeometricConfidenceBranch (Fintype.card ι) D.job.phi D.job.proposal
      D.job.residual D.job.L := by
  have hp : 0 < D.job.L := L_pos _
  have hf := D.bounds
  refine ⟨max_le D.confidence ((div_le_iff₀ (mul_pos (by norm_num) D.job.phi_pos)).mpr ?_),?_⟩
  · linarith only [D.small_proposal,mul_le_mul_of_nonneg_left hf.1 hp.le]
  · rw [D.split.1]
    linarith only [hp,hf.2.1,hf.2.2]

theorem access : D.job.Access (s a) := by
  have hp : 0 < D.job.L := L_pos _
  exact ⟨D.confidence,D.matched,D.small_proposal.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hp]) (Nat.cast_nonneg _))⟩

end Data
end
end PaperMath.Cubic
