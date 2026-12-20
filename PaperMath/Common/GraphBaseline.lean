module

public import PaperMath.Common.GraphBasis
public import PaperMath.Common.GraphCost
public import PaperMath.Common.NoLessonFees
public import PaperMath.Common.BCHCoordinate

/-! L.17. Charge a basis of actual incidence rows and then use the same direct majority rule as for the empty lesson. Unrestricted protocols with a zero record obey the residual lower bound. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees FixedLesson
variable {g : ℕ} {γ : ℝ}

theorem large_log (hr : 1 ≤ r) : 8 * Real.log ((r:ℝ)+1) ≤ L r := by
  have ha : (1:ℝ) ≤ BCH.ell r := by exact_mod_cast BCH.ell_pos hr
  rw [L_eq]
  apply (mul_le_mul_of_nonneg_left (log_le_ell _) (by norm_num : (0:ℝ) ≤ 8)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.log_nonneg (by norm_num))

theorem basis_price (h : HighGirth D g) (hγ : 0 < γ) (B : RowBasis D) :
    γ * (r:ℝ) / 8 ≤ γ * B.rows ∧ γ * B.rows ≤ 2*γ*r/5 := by
  have ha : (r:ℝ) ≤ 8*B.rows := by exact_mod_cast (h.basis_rank B).1
  have hb : 5*(B.rows:ℝ) ≤ 2*r := by exact_mod_cast (h.basis_rank B).2
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ha hγ.le,
    mul_le_mul_of_nonneg_left hb hγ.le]

theorem direct_majority (h : HighGirth D g) (hγ : 0 < γ) (B : RowBasis D) :
    let W := single D h.large hγ
    BCH.MajorityValid W ∧
    worst (majorityProfile W.stage W.p W.δ W.w) ≤ 112*γ*r ∧
    worst (fun x b => γ*B.rows + majorityProfile W.stage W.p W.δ W.w x b) ≤ 113*γ*r := by
  let W := single D h.large hγ
  have hl : 8 * Real.log ((Fintype.card (Fin r):ℝ)+1) ≤ W.L := by
    rw [Fintype.card_fin]
    exact large_log h.pos
  obtain ⟨ha,hb⟩ := BCH.majority_valid W hl (matched h.pos hγ)
  rw [Fintype.card_fin] at hb
  change worst _ ≤ 112*γ*r at hb
  refine ⟨ha,hb,(worst_le _).mpr ?_⟩
  intro x b
  have hf := (worst_le _).mp hb x b
  change γ*B.rows + majorityProfile W.stage W.p W.δ W.w x b ≤ _
  linarith only [hf,(basis_price h hγ B).2,show (0:ℝ) ≤ γ*r by positivity]

theorem no_record_lower (hr : 16 ≤ r) (hγ : 0 < γ) (f : Profile (Fin r)) (b : Bool)
    (T : (single (0 : Mat n r) hr hγ).Presentation f b) :
    γ * Real.log 2 / (2*Real.log 7) * r ≤ worst f := by
  have hr' : 1 ≤ r := by omega
  have h := transcript_lower T (by rw [Fintype.card_fin]; exact L_log hr')
  change γ * price r * L r / (2*Real.log 7) * workflowTker (0 : Mat n r) (stage r) ≤ _ at h
  have h0 : rowSpace (0 : Mat n r) = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.zero_mem _
  rwa [Workflow.zero_residual _ _ h0,Fintype.card_fin,mul_assoc γ,price_eq hr'] at h

theorem empty_lesson_lower (h : HighGirth D g) (hγ : 0 < γ)
    (f : Profile (Fin r)) (b : Bool) (T : (single D h.large hγ).LinearPresentation f b)
    (hz : rowSpace T.S = ⊥) :
    γ / (4 * Real.log 7) * r ≤ worst f := by
  have hu := T.zero_lower hz (matched h.pos hγ).1 (by rw [Fintype.card_fin]; exact L_log h.pos)
  rwa [Fintype.card_fin] at hu

end
end PaperMath.Graph
