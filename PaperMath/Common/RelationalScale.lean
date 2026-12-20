module

public import PaperMath.Common.ComponentCount
public import PaperMath.Common.ComponentRecords
public import PaperMath.Theorem31

/-! N.14, N.17. The actual rank deficiency is m q. Applying the
sufficient scale from Appendix A verifies the geometric branch. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open Masked Fees BCH
open scoped Classical
variable {m r : ℕ} {γ : ℝ}

theorem log_one (hr : 16 ≤ r) : 1 ≤ Real.log ((r:ℝ)+1) := by
  have hl : (16:ℝ) ≤ r := by exact_mod_cast hr
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
    (by linarith : (2:ℝ)^2 ≤ (r:ℝ)+1)
  rw [Real.log_pow,Nat.cast_ofNat] at h
  linarith [two_thirds_lt_log_two]

theorem lambda (m r : ℕ) :
    RankSums.Lambda (stageWidth (stage (m := m) (r := r))) = scale m r := by
  simp [RankSums.Lambda,width,scale,mul_assoc]

theorem appendix_N17 (hr : 16 ≤ r) (m : ℕ) :
    (m:ℝ)*count r ≤ (m:ℝ)*Real.sqrt r ∧
    (m:ℝ)*Real.sqrt r ≤ scale m r ∧
    32 * scale m r ≤ L m r ∧ 9 * ((m:ℝ)*count r + scale m r) ≤ L m r := by
  have h1 := mul_le_mul_of_nonneg_left (count_le hr) (Nat.cast_nonneg (α := ℝ) m)
  have h2 : (m:ℝ)*Real.sqrt r ≤ scale m r :=
    le_mul_of_one_le_right (by positivity) (log_one hr)
  have h3 := (appendix_F42 m (show 1 ≤ r by omega)).1
  exact ⟨h1,h2,h3,by linarith only [h1,h2,h3,scale_nonneg m r]⟩

theorem rational (m r : ℕ) (g : ℚ) :
    risk m r = ((1 / 2 ^ budget m r : ℚ) : ℝ) ∧
    (g:ℝ) * price m r = ((g / budget m r : ℚ) : ℝ) := by
  simp [risk,price,div_eq_mul_inv]

theorem theta_log (hr : 16 ≤ r) (m : ℕ) :
    32 * ((m:ℝ) * Real.sqrt r * Real.log (r:ℝ)) ≤ L m r ∧
    L m r ≤ 256 * ((m:ℝ) * Real.sqrt r * Real.log (r:ℝ)) := by
  obtain ⟨hl,hu⟩ := appendix_F42 m (show 1 ≤ r by omega)
  have h : (16:ℝ) ≤ r := by exact_mod_cast hr
  have h1 := Real.log_le_log (by linarith : 0 < (r:ℝ))
    (by linarith : (r:ℝ) ≤ (r:ℝ) + 1)
  have h2 := Real.log_le_log (by positivity : 0 < (r:ℝ)+1)
    (by nlinarith : (r:ℝ)+1 ≤ (r:ℝ)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at h2
  have hn : 0 ≤ (m:ℝ) * Real.sqrt r := by positivity
  unfold scale at hl hu
  exact ⟨by linarith only [hl,mul_le_mul_of_nonneg_left h1 hn],
    by linarith only [hu,mul_le_mul_of_nonneg_left h2 hn]⟩

namespace Components
variable (T : Forest r (count r)) (P : Mask m r (Fin (r-count r))) (B : Setup m r γ)

theorem regime :
    let W := B.job T.Q P
    GeometricConfidenceBranch (Fintype.card (Pos m r)) W.phi W.proposal W.residual W.L := by
  let W := B.job T.Q P
  apply geometricConfidence_of_rank_scale W.M W.stage W.nonempty W.large W.L
  change 9 * (((Fintype.card (Pos m r) - (records T.Q P).rank : ℕ) : ℝ) +
    RankSums.Lambda (stageWidth stage)) ≤ L m r
  rw [T.null P,Nat.cast_mul,lambda]
  exact (appendix_N17 B.wide m).2.2.2

theorem residual_term :
    let W := B.job T.Q P
    W.w * W.L / (2 * Real.log 7) * W.residual =
      Real.log 2 / (2 * Real.log 7) * γ * ((m:ℝ)*count r) := by
  change γ * price m r * L m r / (2 * Real.log 7) * workflowTker (records T.Q P) stage = _
  rw [mul_assoc,price_eq B.blocks B.pos,residual_eq T.Q P T.rows,T.appendix_N16]
  ring

end Components
end
end PaperMath.Relational
