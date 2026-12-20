module

public import PaperMath.Common.RelativeGeometry

/-! F.9–F.12. Exact rational parameters with D = 32. The rank-based sufficient condition implies the three displayed requirements before any policy is chosen. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH Fees FixedLesson
variable {m r : ℕ}

variable (m : ℕ) (hr : 16 ≤ r+1)

theorem parameter_values :
    (job m hr).δ = ((1 / 2^budget (m+1) (r+1):ℚ):ℝ) ∧
    (job m hr).w = ((1 / budget (m+1) (r+1):ℚ):ℝ) ∧
    (job m hr).γ = 1 ∧ (∀ i, (job m hr).p i = 1/4) ∧
    (job m hr).L = budget (m+1) (r+1) * Real.log 2 ∧
    (job m hr).w * (job m hr).L / (job m hr).γ = Real.log 2 ∧ (job m hr).Matched := by
  have hm := Nat.succ_pos m
  have ha := Nat.succ_pos r
  obtain ⟨h1,h2⟩ := inputs (m+1) (r+1)
  refine ⟨h1,h2,rfl,fun _ => rfl,L_eq _ _,?_,?_⟩
  · change price (m+1) (r+1) * L (m+1) (r+1) / 1 = _
    rw [div_one,price_eq hm ha]
  · change 1/2 ≤ price (m+1) (r+1) * L (m+1) (r+1) ∧
      price (m+1) (r+1) * L (m+1) (r+1) ≤ 2*(1:ℝ)
    rw [mul_one]
    exact matched hm ha

theorem parameter_scale :
    1 ≤ scale (m+1) (r+1) ∧
    9*(1+scale (m+1) (r+1)) ≤ 32*scale (m+1) (r+1) ∧
    32 * scale (m+1) (r+1) ≤ (job m hr).L ∧ (job m hr).L ≤ 128 * scale (m+1) (r+1) := by
  have h1 : (1:ℝ) ≤ (m+1:ℕ) := by exact_mod_cast Nat.succ_pos m
  have h2 : (1:ℝ) ≤ (r+1:ℕ) := by exact_mod_cast Nat.succ_pos r
  have h : 1 ≤ scale (m+1) (r+1) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_sqrt.mpr h2)) (Relational.log_one hr)
  exact ⟨h,by linarith,appendix_F42 _ (Nat.succ_pos _)⟩

theorem scale_condition :
    9*((job m hr).d + RankSums.Lambda (stageWidth (job m hr).stage)) ≤ (job m hr).L := by
  rw [deficiency_eq]
  change 9 * (1 + RankSums.Lambda (stageWidth (stage (m := m+1) (r := r+1)))) ≤ _
  rw [Relational.lambda]
  have h := parameter_scale m hr
  exact h.2.1.trans h.2.2.1

theorem confidence_requirements :
    let W := job m hr
    Real.log ((Fintype.card (World m r):ℝ)+1) ≤ W.L ∧
    1 + W.phi + 8 ≤ W.L ∧ W.proposal/W.phi ≤ W.L ∧ W.proposal = acq (m+1) (r+1) := by
  let W := job m hr
  have h := appendix_A19 W.M W.stage W.nonempty W.large W.L (scale_condition m hr)
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  obtain ⟨h3,h4⟩ := max_le_iff.mp h2
  refine ⟨h1,?_,h4,uniform_P⟩
  rw [← deficiency_eq m hr]
  exact h3

theorem matched_job : (job m hr).Matched := (parameter_values m hr).2.2.2.2.2.2

theorem regime : (job m hr).Regime :=
  Or.inr (geometricConfidence_of_rank_scale _ _ (job m hr).nonempty (job m hr).large
    (job m hr).L (scale_condition m hr))

theorem confidence_per_bit :
    let n := r+1
    let t := Real.log ((n:ℝ)+1)/Real.sqrt n
    let u := (job m hr).L / (Fintype.card (World m r):ℝ)
    32 * t ≤ u ∧ u ≤ 128 * t := by
  change 32 * _ ≤ L (m+1) (r+1) / (Fintype.card (Pos (m+1) (r+1)):ℝ) ∧
    L (m+1) (r+1) / (Fintype.card (Pos (m+1) (r+1)):ℝ) ≤ 128 * _
  rw [Masked.card]
  exact confidence_ratio (Nat.succ_pos _) (Nat.succ_pos _)

open Filter Topology in
theorem confidence_limit (blocks : ℕ → ℕ) :
    Tendsto (fun n => L (blocks n + 1) n / (((blocks n + 1)*n:ℕ):ℝ)) atTop (𝓝 0) :=
  sublinear_confidence _ (fun _ => Nat.succ_pos _)

end
end PaperMath.Relative
