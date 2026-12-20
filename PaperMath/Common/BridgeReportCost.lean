module

public import PaperMath.Common.BridgeReportUpper
public import PaperMath.Common.BridgeNoLesson

/-! Proposition H.1. Condition on either bit, obtain the count and fee bounds, then take the actual infimum. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

open Fees

theorem mean_fee (C : X.Ledger) {w γ M : ℝ}
    (hw : 0 < w) (hg : 0 < γ) (hM : C.Budget w γ M) :
    C.meanCount * min γ w ≤ M := by
  have hb (x) : (C.meanPaid x + ∑ i, C.meanQueries x i) * min γ w ≤ M := by
    rw [mul_comm,mul_add]
    exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (C.meanPaid_nonneg x))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg
        fun i _ => C.meanQueries_nonneg x i))).trans (C.budget_split hw hg hM x)
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hb x
  rw [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm _ M] at h
  rw [Ledger.meanCount,div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact h

variable {W : Workflow ι ρ m} {f : Profile ι} (P : Model W f)

theorem fixed_bit (he : W.δ ≤ 1/8) (b : Bool) :
    (Fintype.card ι:ℝ)/4 ≤ (P.C b).meanCount ∧
    (P.C b).meanCount * min W.γ W.w ≤ worst f := by
  obtain ⟨hm,hmR⟩ := D2.block_count_bounds W.stage W.nonempty (by have := W.large; omega)
  exact ⟨count_bound (P.X b) (P.C b) (P.ends b) W.wpos W.γpos (P.view b).budget hm hmR
    W.large W.δpos he (P.reliable b),mean_fee (P.X b) (P.C b) W.wpos W.γpos (P.view b).budget⟩

/-- Conditioning on the initial bit handles every independent distribution,
including a point mass. -/
theorem appendix_H1 (he : W.δ ≤ 1/8) (q : Bool → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hs : ∑ b, q b = 1) :
    (Fintype.card ι:ℝ)/4 ≤ ∑ b, q b * (P.C b).meanCount ∧
    (Fintype.card ι:ℝ)/4 * min W.γ W.w ≤ worst f := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
    mul_le_mul_of_nonneg_left (fixed_bit P he b).1 (hq b)
  rw [← Finset.sum_mul,hs,one_mul] at h
  refine ⟨h,(mul_le_mul_of_nonneg_right h (le_min W.γpos.le W.wpos.le)).trans ?_⟩
  have hu := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
    mul_le_mul_of_nonneg_left (fixed_bit P he b).2 (hq b)
  rw [← Finset.sum_mul,hs,one_mul] at hu
  rw [Finset.sum_mul]
  simpa only [mul_assoc] using hu

theorem price_bound (W : Workflow ι ρ m) (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w * W.L) :
    W.γ * Fintype.card ι / (8*W.L) ≤ (classes W).ad := by
  apply Fees.lower (available W he).2.2
  rintro f ⟨P⟩
  obtain ⟨h,hf⟩ := fixed_bit P he false
  have hl : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have hl' : 0 < W.L := by linarith
  apply le_trans _ hf
  apply le_trans _ (mul_le_mul h (Acquisition.min_price W.γpos hl hp)
    (div_nonneg W.γpos.le (by positivity)) ((by positivity : (0:ℝ) ≤ Fintype.card ι / 4).trans h))
  exact le_of_eq (by field_simp; ring)

end Report

end
end PaperMath.Bridge
