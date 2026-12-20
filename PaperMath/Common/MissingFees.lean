module

public import PaperMath.Appendix.I1
public import PaperMath.Common.FixedPerformance

/-! F.46. The expected charge is forced in each world by the missing
coordinates, with no assumption on the number of messages. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E]

theorem half_log {δ : ℝ} (hd : 0 < δ) (he : δ ≤ 1/8) :
    Real.log (1/δ)/2 ≤ Real.log ((1-δ)/δ) := by
  have hd1 : 0 < 1-δ := by linarith
  have h : 1/δ ≤ ((1-δ)/δ)^2 := by
    field_simp
    nlinarith [sq_nonneg δ]
  have hc := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hc
  norm_num at hc ⊢
  linarith

theorem perMissing_le {δ : ℝ} (hd : 0 < δ) (he : δ ≤ 1/8) :
    7 * Real.log (1/δ) / (16 * Real.log 7) ≤ perMissing δ := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hL : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have h := mul_le_mul (by linarith : (7:ℝ)/8 ≤ 1-δ) (half_log hd he)
    (by positivity) (by linarith)
  unfold perMissing
  field_simp
  linarith

namespace Experiment.Ledger
variable {X : Experiment ι ρ A E m} (C : X.Ledger)
variable {w γ K δ : ℝ} {S : Finset ι}

theorem missing_sum (hS : ReadsOnly X.M S) (hd : 0 < δ) (hd' : δ < 1/2)
    (hr : X.Reliable δ) (x : ι → ZMod 2)
    (hf : ∀ i, Integrable (fun z => (C.queries x z i : ℝ)) X.μ) :
    ((Fintype.card ι - S.card : ℕ) : ℝ) * perMissing δ ≤ ∑ i, C.meanQueries x i := by
  have h := Finset.sum_le_sum (s := Sᶜ) fun i hi =>
    let t := C.appendix_I3 hS hd hd' hr x (Finset.mem_compl.mp hi) (hf i)
    t.1.trans t.2
  rw [Finset.sum_const,Finset.card_compl,nsmul_eq_mul] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => integral_nonneg fun _ => Nat.cast_nonneg _))

theorem appendix_F46 (hS : ReadsOnly X.M S) (hd : 0 < δ) (he : δ ≤ 1/8)
    (hr : X.Reliable δ) (x : ι → ZMod 2)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    7 * w * Real.log (1/δ) / (16 * Real.log 7) * ((Fintype.card ι - S.card : ℕ) : ℝ) ≤
      ∫ z, C.fee w γ x z ∂X.μ := by
  have h := C.missing_sum hS hd (by linarith) hr x (C.queries_integrable hw hg.le hK x)
  have hq := C.queries_integrable hw hg.le hK x
  have hp := C.paid_integrable hw.le hg hK x
  have hu := (mul_le_mul_of_nonneg_left (perMissing_le hd he)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι - S.card))).trans h
  unfold fee
  rw [integral_add (hp.const_mul _) ((integrable_finsetSum _ (fun i _ => hq i)).const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => hq i)]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hg.le
    (integral_nonneg (fun _ => Nat.cast_nonneg _))))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hu hw.le)

end Experiment.Ledger
end
end PaperMath.Observation

namespace PaperMath.Fees.Workflow
noncomputable section
open Observation
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
    {f : Profile ι} {b : Bool} {S : Finset ι}

theorem Presentation.coordinate (T : W.Presentation f b) (hS : ReadsOnly W.M S)
    (he : W.δ ≤ 1/8) (x : ι → ZMod 2) :
    7 * W.w * W.L / (16 * Real.log 7) * ((Fintype.card ι - S.card : ℕ) : ℝ) ≤ f x b := by
  rw [← T.actual x]
  exact T.C.appendix_F46 (by rw [T.matrix_eq]; exact hS) W.δpos he T.reliable x
    W.wpos W.γpos T.budget

theorem Presentation.coordinate_lower (T : W.Presentation f b) (hS : ReadsOnly W.M S)
    (he : W.δ ≤ 1/8) (hw : W.γ/2 ≤ W.w * W.L) :
    7 * W.γ / (32 * Real.log 7) * ((Fintype.card ι - S.card : ℕ) : ℝ) ≤ worst f := by
  apply le_trans _ ((T.coordinate hS he 0).trans (le_worst f 0 b))
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  field_simp
  linarith

end
end PaperMath.Fees.Workflow
