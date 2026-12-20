module

public import PaperMath.Common.BridgeBCH
public import PaperMath.Common.BridgeNoLesson
public import PaperMath.Appendix.ICode
public import PaperMath.Common.AcquisitionRatio

/-! I.4–I.6. Use the prescribed row basis of the single-block code at the given prices, risk and noise vector. The fixed record has exactly h paid bits. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson BCH Masked LinearStageExecution CoordinateRecord


namespace CodeCase
variable {r d : ℕ} {κ : Type*}
/-- Common numerical data for comparing two records, without imposing
the particular prices or homogeneous noise of the repeated-block example. -/
structure Data (r : ℕ) where
  large : 16 ≤ r
  p : Pos 1 r → ℝ
  noise : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8
  δ : ℝ
  δpos : 0 < δ
  w : ℝ
  γ : ℝ
  wpos : 0 < w
  γpos : 0 < γ

variable (B : Data r)

def job (H : Matrix κ (Fin r) (ZMod 2)) : Workflow (Pos 1 r) (Masked.Rows 1 κ) 1 where
  M := records H 0
  stage := Masked.stage
  nonempty j := by rw [width]; exact le_trans (by decide) B.large
  large := by rw [Masked.card,one_mul]; exact B.large
  p := B.p
  noise := B.noise
  δ := B.δ
  δpos := B.δpos
  w := B.w
  wpos := B.wpos
  γ := B.γ
  γpos := B.γpos

variable {C : Code r} (hd : C.Minimum d) (hreg : D2.Regime C.single Masked.stage B.δ)

include hd hreg

theorem small_risk : B.δ ≤ 1/8 := by
  have hr : (16:ℝ) ≤ r := by exact_mod_cast B.large
  have hl := (Code.appendix_I6 hd B.large hreg).1
  have hh := (Real.log_le_log_iff (by positivity : 0 < (r:ℝ)+1) (one_div_pos.mpr B.δpos)).mp hl
  rw [le_div_iff₀ B.δpos] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hr B.δpos.le,B.δpos]

theorem fixed_fee :
    ∃ P,
      Taught (job B C.H) (rawLesson C.H 0 C.independent) P ∧ P.width = C.h ∧
      worst P.fees ≤ C.directFee d B.δ B.w B.γ := by
  have hh := (Code.appendix_I6 hd B.large hreg).1
  have hl : Real.log ((Fintype.card (Pos 1 r):ℝ)+1) ≤ (job B C.H).L := by
    rw [Masked.card,one_mul]; exact hh
  obtain ⟨P,hP,hf⟩ := prescribed (job B C.H) (rawLesson C.H 0 C.independent) hl
  refine ⟨P,hP,?_,?_⟩
  · rw [hP.2.1]
    simp [spaces]
    exact (current_dim C.H C.independent (0 : Fin 1)).trans (Fintype.card_fin C.h)
  apply hf.trans
  change B.γ * size (stage := Masked.stage) (spaces C.H 1) + B.w * ((2^34:ℝ) *
    (Real.log (1/B.δ) * mass (stage := Masked.stage) (spaces C.H 1) +
      RankSums.P (stageWidth (Masked.stage (m := 1) (r := r))) +
      Real.log (1/B.δ)/(Fintype.card (Pos 1 r):ℝ)^2)) ≤ _
  rw [uniform_size C.H C.independent,Fintype.card_fin,one_mul,uniform_mass,
    uniform_P,Masked.card,one_mul,Nat.cast_one,one_mul,one_mul]
  have h0 := (Real.log_nonneg (by simp : (1:ℝ) ≤ (r:ℝ)+1)).trans hh
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd.mass_bound h0) le_rfl)
      le_rfl) (by norm_num)) B.wpos.le)
end CodeCase

end
end PaperMath.Bridge
