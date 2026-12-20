module

public import PaperMath.Common.AdviceAverage
public import PaperMath.Common.AdviceNumerics
public import PaperMath.Common.SoloCosts

/-! H.23 on the original observation ledger at each fixed value of
the independent bit. The averages are over all words and all samples. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open Advice
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E 1} (C : X.Ledger) {w γ δ K : ℝ}

theorem appendix_H23 (hR : 16 ≤ Fintype.card ι) (he : δ ≤ 1/8)
    (hrisk : X.Reliable δ) (hp : C.FinitePaid) (hq : C.FiniteReads) :
    Fintype.card ι / Real.log 7 *
      max (Real.log (Fintype.card ι / (32*(C.uniformPaid+1)))) 0 ≤
      16*C.uniformReads+1 := by
  have hr : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by omega)
  exact tradeoff hr C.uniformPaid_nonneg (Nat.cast_nonneg _)
    (cut_upper C.uniformPaid_nonneg) (cut_upper C.uniformReads_nonneg)
    (C.padded_success hr he hrisk hp hq)

theorem uniform_fee (hw : 0 < w) (hg : 0 < γ) (hk : C.Budget w γ K) :
    γ * C.uniformPaid + w * C.uniformReads ≤ K := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => C.budget_split hw hg hk x
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card _ : ℝ)] at h
  rw [uniformPaid,uniformReads,← mul_div_assoc,← mul_div_assoc,← add_div,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact h

theorem uniform_budget (hw : 0 < w) (hg : 0 < γ) (hk : C.Budget w γ K) :
    C.uniformPaid ≤ K/γ ∧ C.uniformReads ≤ K/w := by
  have h := C.uniform_fee hw hg hk
  rw [le_div_iff₀ hg,le_div_iff₀ hw,mul_comm C.uniformPaid,mul_comm C.uniformReads]
  exact ⟨(le_add_of_nonneg_right (mul_nonneg hw.le C.uniformReads_nonneg)).trans h,
    (le_add_of_nonneg_left (mul_nonneg hg.le C.uniformPaid_nonneg)).trans h⟩

theorem advice_bound (hR : 16 ≤ Fintype.card ι) (he : δ ≤ 1/8)
    (hrisk : X.Reliable δ) (hw : 0 < w) (hg : 0 < γ) (hk : C.Budget w γ K) :
    target (Fintype.card ι) C.uniformPaid ≤ 16*C.uniformReads+1 :=
  C.appendix_H23 hR he hrisk (C.paid_integrable hw.le hg hk)
    (C.queries_integrable hw hg.le hk)

end
end PaperMath.Observation.Experiment.Ledger

namespace PaperMath.Fees.Workflow.Presentation
noncomputable section
open Advice
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {W : Workflow ι ρ 1}
  {f : Profile ι} {b : Bool} (Z : W.Presentation f b)

theorem advice (he : W.δ ≤ 1/8) :
    target (Fintype.card ι) Z.C.uniformPaid ≤ 16*Z.C.uniformReads + 1 ∧
    W.γ * Z.C.uniformPaid + W.w * Z.C.uniformReads ≤ worst f :=
  ⟨Z.C.advice_bound W.large he Z.reliable W.wpos W.γpos Z.budget,
    Z.C.uniform_fee W.wpos W.γpos Z.budget⟩

theorem matched_average (hp : W.γ/2 ≤ W.w * W.L) {D F : ℝ}
    (hk : worst f ≤ D * W.γ * F) :
    Z.C.uniformPaid ≤ D * F ∧ Z.C.uniformReads ≤ 2 * D * W.L * F := by
  obtain ⟨h1,h2⟩ := Z.C.uniform_budget W.wpos W.γpos Z.budget
  have hγ := W.γpos
  have hw := W.wpos
  have hl : 0 < W.L := pos_of_mul_pos_right (by linarith : 0 < W.w * W.L) hw.le
  refine ⟨h1.trans ((div_le_iff₀ hγ).mpr (by linarith only [hk])),?_⟩
  have hn := Z.C.uniformReads_nonneg
  have hh := mul_le_mul_of_nonneg_right hp hn
  have ht := mul_le_mul_of_nonneg_right (((le_div_iff₀ hw).mp h2).trans hk) hl.le
  apply le_of_mul_le_mul_left _ hγ
  linarith only [hh,ht]

end
end PaperMath.Fees.Workflow.Presentation
