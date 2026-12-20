module

public import PaperMath.Common.BridgeSingleTotal

/-! H.20. The two numerical comparisons and the resulting lower bound for each original experiment, via reached stages alone. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy 


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
theorem scale_log {R δ : ℝ} (hR : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) :
    0 ≤ Real.log (7*R/(32*δ)) ∧
    Real.log (R/δ) ≤ 2 * Real.log (7*R/(32*δ)) := by
  have hr : 128 ≤ R/δ := (le_div_iff₀ hd).mpr (by linarith)
  have ha : 0 < R/δ := by linarith
  have hb : 7*R/(32*δ) = (7/32) * (R/δ) := by ring
  have h1 : 1 ≤ 7*R/(32*δ) := by linarith
  have h2 : R/δ ≤ (7*R/(32*δ))^2 := by
    rw [hb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) ha.le,ha.le]
  have h := Real.log_le_log ha h2
  rw [Real.log_pow] at h
  exact ⟨Real.log_nonneg h1,by norm_num at h; exact h⟩

theorem constants {R δ M : ℝ} (hR : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8)
    (hm : (1-δ)*R ≤ M) :
    0 < M ∧
    7*R/(64*Real.log 7) * Real.log (R/δ) ≤
      7*R/(32*Real.log 7) * Real.log (7*R/(32*δ)) ∧
    7*R/(32*Real.log 7) * Real.log (7*R/(32*δ)) ≤
      M/(4*Real.log 7) * Real.log (M/(4*δ)) := by
  have hp : 0 < R := by linarith
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  have hM : 7*R/8 ≤ M := by nlinarith
  obtain ⟨h0,h1⟩ := scale_log hR hd he
  refine ⟨by linarith,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 7*R/(64*Real.log 7))
    exact h.trans_eq (by ring)
  have h2 : 7*R/(32*δ) ≤ M/(4*δ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hM hd.le]
  have h3 : 7*R/(32*Real.log 7) ≤ M/(4*Real.log 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hM h7.le]
  exact mul_le_mul h3 (Real.log_le_log (by positivity) h2) h0
    ((show 0 ≤ 7*R/(32*Real.log 7) by positivity).trans h3)

theorem appendix_H20 (hs : Function.Bijective X.stage) {δ : ℝ} (hr : X.Reliable δ)
    (C : X.Ledger) {w γ K : ℝ} (hend : terminates X C) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hM : X.M = 0) (hR : 16 ≤ Fintype.card ι)
    (hd : 0 < δ) (he : δ ≤ 1/8) :
    7*Fintype.card ι/(64*Real.log 7) * Real.log (Fintype.card ι/δ) ≤ queries X C := by
  obtain ⟨hp,hl,hb⟩ := constants (R := Fintype.card ι) (by exact_mod_cast hR) hd he
    (appendix_H18 X hs hr)
  exact hl.trans (hb.trans (average_charge X hs hr C hend hw hg hK hM hd hp))

open Fees

theorem conditional_lower {W : Workflow ι ρ m} {f : Profile ι} (P : Model W f) (b : Bool)
    (hM : W.M = 0) (hs : Function.Bijective W.stage) (he : W.δ ≤ 1/8) :
    7 * W.w * Fintype.card ι / (64 * Real.log 7) * Real.log (Fintype.card ι/W.δ) ≤
      worst f := by
  have h := appendix_H20 (P.X b) (by rw [P.stage b]; exact hs) (P.reliable b) (P.C b)
    (P.ends b) W.wpos W.γpos (P.view b).budget ((P.matrix b).trans hM) W.large W.δpos he
  have hp := prices (P.X b) (P.C b) W.wpos W.γpos (P.view b).budget
  have hn := mul_nonneg W.γpos.le (fees_nonnegative (P.X b) (P.C b)).1
  exact (le_of_eq (by ring : 7 * W.w * Fintype.card ι / (64 * Real.log 7) *
    Real.log (Fintype.card ι/W.δ) =
    W.w * (7*Fintype.card ι/(64*Real.log 7) * Real.log (Fintype.card ι/W.δ)))).trans
      ((mul_le_mul_of_nonneg_left h W.wpos.le).trans ((le_add_of_nonneg_left hn).trans hp))
end Single

end
end PaperMath.Bridge
