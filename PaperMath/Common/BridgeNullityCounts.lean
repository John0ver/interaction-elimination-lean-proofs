module

public import PaperMath.Common.BridgeLimitedMain
public import PaperMath.Appendix.B7
public import PaperMath.Common.SoloCosts

/-! B.7. Separate actual expected paid bits and observations before using any relation between prices. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees GeometricStageExecution MeasureTheory
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Nullity

variable (W : Workflow ι ρ m)

theorem initial_counts (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    ∃ (f : Profile ι) (P : Model W f), P.initial ∧ P.Limited (allowance W) ∧
      ∀ x b, (P.C b).meanPaid x ≤ 10 * W.phi ∧
      (∑ i, (P.C b).meanQueries x i) ≤ ∑ j, Bound W.M W.stage W.δ j := by
  obtain ⟨D,hD⟩ := exists_initial_stage_lessons W.M W.stage W.nonempty
  obtain ⟨P,hw,_,hu,hr,hf⟩ := (geometricCells W D).bounded hl
  refine ⟨P.fees,P.model hr,⟨_,P.phase hr⟩,P.limited hr hu,fun x b => ?_⟩
  have he : ((P.model hr).C b).meanPaid x = P.width := by
    change (∫ _z, (P.width:ℝ) ∂(P.X b).μ) = _
    rw [integral_const,probReal_univ,one_smul]
  have hh : P.fees x b = W.γ * ((P.model hr).C b).meanPaid x +
      W.w * ∑ i, ((P.model hr).C b).meanQueries x i :=
    ((P.model hr).view b).fee_eq x
  rw [he,hw] at hh ⊢
  refine ⟨hD,?_⟩
  have h := hf x b
  rw [hh] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) W.wpos

theorem query_estimate (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hp : proposal W / W.phi ≤ W.L) :
    (∑ j, Bound W.M W.stage W.δ j) ≤ (2:ℝ)^36 * W.L * W.phi := by
  have hr : 1 ≤ Fintype.card ι := by have := W.large; omega
  have ht := D2.one_le_workflowPhi W.M W.stage W.nonempty
    (D2.block_count_bounds W.stage W.nonempty hr).1
  have hv := (div_le_iff₀ W.phi_pos).mp hp
  have hn : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ Fintype.card ι + 1)).trans hl
  have hq : W.L / (Fintype.card ι:ℝ)^2 ≤ W.L * W.phi := by
    apply le_trans (div_le_self hn (one_le_pow₀ (by exact_mod_cast hr)))
    exact le_mul_of_one_le_right hn ht
  rw [D2.sum_stage_bounds _ _ _ hr]
  change (2:ℝ)^34 * (2 * W.L * W.phi + proposal W + W.L / (Fintype.card ι:ℝ)^2) ≤ _
  linarith only [hv,hq]

end Nullity

end
end PaperMath.Bridge
