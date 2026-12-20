module

public import PaperMath.Common.BridgeCells

/-! The geometric initial lesson is an actual admissible protocol. The record chooses the labels before any block is observed. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol GeometricStageExecution
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

variable (W : Workflow ι ρ m)

def geometricCells (D : ∀ j, StageRecordLesson W.M W.stage j) :
    Cells W (Codec.Labels (fun j => (D j).bits)) where
  width := ∑ j, (D j).bits
  code := Codec.labels _
  encode t j := (D j).encode t
  cell t j y := (D j).decode (t j) y
  mass j := 2 * geometricF (stageKnowledge (rowSpace W.M) W.stage j.val)
  nonneg j := mul_nonneg (by norm_num) (geometricF_nonneg _)
  fits x j := (D j).contains x _ (prefix_correct W.stage x j.val)
  cert t j y z := (D j).certificate_bound (t j) y z

theorem initial_witness (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    ∃ f ∈ (classes W).initial, ∀ x b,
      f x b ≤ W.γ * (10 * W.phi) + W.w * ∑ j, Bound W.M W.stage W.δ j := by
  obtain ⟨D,hD⟩ := exists_initial_stage_lessons W.M W.stage W.nonempty
  obtain ⟨P,_,_,hr,hf⟩ := (geometricCells W D).realize hL
  refine ⟨P.fees,P.initial_mem hr,fun x b => (hf x b).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hD W.γpos.le) le_rfl

def proposal (W : Workflow ι ρ m) := RankSums.P (stageWidth W.stage)

theorem scalar {T : ℝ} (ht : 1 ≤ T) (hp : W.w * W.L ≤ 2 * W.γ)
    (ha : proposal W ≤ 16 * W.L * T) :
    W.γ * (10*T) + W.w * (2^34 * (2 * W.L * T + proposal W +
        W.L / (Fintype.card ι:ℝ)^2)) ≤ D2.feeConstant * W.γ * T := by
  have h := D2Fee.geometric_branch (R := Fintype.card ι) (by have := W.large; omega)
    ht ha W.wpos.le W.γpos.le hp
  unfold D2.feeConstant
  linarith only [h]

theorem initial_upper {T : ℝ} (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hp : W.w * W.L ≤ 2 * W.γ) (ht : 1 ≤ T) (hf : W.phi ≤ T)
    (ha : proposal W ≤ 16 * W.L * T) :
    ∃ f ∈ (classes W).initial, ∀ x b, f x b ≤ D2.feeConstant * W.γ * T := by
  obtain ⟨f,hf',hb⟩ := initial_witness W hL
  have hl : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
  refine ⟨f,hf',fun x b => (hb x b).trans (le_trans ?_ (scalar W ht hp ha))⟩
  rw [D2.sum_stage_bounds _ _ _ (by have := W.large; omega)]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
    (by norm_num)) W.γpos.le) (mul_le_mul_of_nonneg_left ?_ W.wpos.le)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) le_rfl) le_rfl

end
end PaperMath.Bridge
