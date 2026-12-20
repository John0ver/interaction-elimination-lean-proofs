module

public import PaperMath.Common.CompleteKernel
public import PaperMath.Common.CompleteNonlinear

/-! J.40–J.42. A fixed label can use a variable-length interactive
prefix with private abandonment. The uniform communication bound is
averaged on the same prior as the actual per-world observation charges. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open scoped Classical
variable {ι ρ κ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
    {X : Experiment ι ρ A E 1} (C : X.Ledger) {w γ K δ : ℝ}

theorem label_certificate (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hrisk : X.Reliable δ) (x : ι → ZMod 2) :
    IsCertificate 0 (orthogonal (rowSpace S) : Set (ι → ZMod 2))
      (fun i => (2*Real.log 7 / Real.log (1/δ)) * C.meanQueries x i) := by
  have hL : 0 < Real.log (1/δ) := by linarith [Acquisition.log_eight hd he]
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  refine ⟨fun i => mul_nonneg (by positivity) (C.meanQueries_nonneg _ _),?_⟩
  intro v hv hn
  have hk : S.mulVec v = 0 := by
    change v ∈ orthogonal (rowSpace S) at hv
    rw [orthogonal_rowSpace] at hv
    exact hv
  have h := C.appendix_J39 S hS hw hg hK hd he hrisk x v hk hn
  rw [← Finset.mul_sum,div_mul_eq_mul_div,le_div_iff₀ hL]
  linarith only [h.1.trans h.2]

theorem appendix_J40 (S : Matrix κ ι (ZMod 2)) (D : InitialEncoding C S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (he : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    (S.rank:ℝ)/2 ≤ C.uniformPaid :=
  C.communication_lower S D hw hg hK he hrisk

theorem label_fee (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S) (D : InitialEncoding C S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    γ * ((S.rank:ℝ)/2) + w * Real.log (1/δ) / (2*Real.log 7) * workflowTker S X.stage ≤ K := by
  apply add_uniform_lower C.meanPaid hg.le (C.appendix_J40 S D hw hg hK he hrisk)
  intro x
  have hL : 0 < Real.log (1/δ) := by linarith [Acquisition.log_eight hd he]
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have h := tau_le_certificate (C.label_certificate S hS hw hg hK hd he hrisk x)
  rw [certificateMass,← Finset.mul_sum,div_mul_eq_mul_div,le_div_iff₀ hL] at h
  apply le_trans _ (C.budget_split hw hg hK x)
  apply add_le_add le_rfl
  rw [OneBlock.tker,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h hw.le]

end
end PaperMath.Observation.Experiment.Ledger

namespace PaperMath.Complete
noncomputable section
abbrev G (R : ℕ) := geometricG (⊤ : Submodule (ZMod 2) (Fin R → ZMod 2))
end
end PaperMath.Complete

namespace PaperMath.Fees.Workflow.LinearPresentation
noncomputable section
open Complete JIsolation Observation
variable {R : ℕ} {ρ : Type*} {W : Workflow (Fin R) ρ 1}
    {f : Profile (Fin R)} {b : Bool} (T : W.LinearPresentation f b)
include T

theorem appendix_J41 (hp : W.γ/2 ≤ W.w * W.L) (he : W.δ ≤ 1/8) :
    W.γ / (4 * Real.log 7) * W.psi ≤ worst f := by
  let _ := T.finite
  have hm := T.C.label_fee T.S T.label T.code W.wpos W.γpos T.budget
    W.δpos he T.reliable
  have h7 : 1/2 < Real.log 7 := by
    linarith [two_thirds_lt_log_two,Real.log_le_log (by norm_num : (0:ℝ)<2)
      (by norm_num : (2:ℝ)≤7)]
  have hg := W.γpos
  have hc : W.γ / (4 * Real.log 7) ≤ W.γ / 2 := by
    apply div_le_div_of_nonneg_left hg.le (by norm_num)
    linarith
  have ht : W.γ / (4 * Real.log 7) ≤ W.w * W.L / (2 * Real.log 7) := by
    have h7' : 0 < Real.log 7 := by linarith
    field_simp
    linarith
  have hgeo := workflowG_le_rank_residual T.X.M T.S T.X.stage T.legal
  rw [T.matrix_eq,T.stage_eq] at hgeo
  rw [T.stage_eq] at hm
  apply le_trans _ hm
  apply (mul_le_mul_of_nonneg_left hgeo (show 0 ≤ W.γ/(4 * Real.log 7) by
    have : 0 < Real.log 7 := by linarith
    positivity)).trans
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg T.S.rank)).trans_eq (by ring))
    (mul_le_mul_of_nonneg_right ht (workflowTker_nonneg _ _))

theorem appendix_J42 (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8)
    (hp : W.γ/2 ≤ W.w * W.L) :
    W.γ * (G R + acquisition R W.L) / 2^13 ≤ worst f := by
  have hr : 16 ≤ R := by simpa using W.large
  have hg := W.γpos
  have hG : fullF R ≤ G R := geometricF_le_geometricG _
  have hg0 : 0 ≤ G R :=
    (Acquisition.F_pos (R := R) (by omega)).le.trans hG
  have h := T.appendix_J41 hp he
  rw [Workflow.psi,OneBlock.psi,hm] at h
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have h8 : W.γ / 8 * G R ≤ worst f := by
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hg.le (by positivity) (by linarith [BSC.log_seven_lt_two])) hg0).trans h
  by_cases hL : W.L ≤ R
  · have ha := T.toPresentation.appendix_J36 he hp hL
    have hx : 2 ≤ W.L := Acquisition.log_eight W.δpos he
    linarith only [ha,h8,mul_nonneg hg.le hg0,mul_nonneg hg.le (Correction.acq_floor R hx).1]
  · have ha := (acquisition_high hr (le_of_not_ge hL)).trans hG
    linarith only [mul_le_mul_of_nonneg_left ha hg.le,h8,mul_nonneg hg.le hg0]

end
end PaperMath.Fees.Workflow.LinearPresentation
