module

public import PaperMath.Common.BridgeKernelChange

/-! B.9. Conditional Jensen with the exact intermediate constant and original query expectations. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment


namespace Residual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {δ w γ K : ℝ}

theorem intermediate (hd : 0 < δ) (hl : Real.log 17 ≤ Real.log (1/δ))
    {q : ℝ} (h : 1-δ ≤ q) :
    Real.log (1/δ) / 2 ≤ 3/4 * (Real.log (1/δ) - Real.log (4/3)) ∧
    3/4 * (Real.log (1/δ) - Real.log (4/3)) ≤ q * Real.log (q/δ) := by
  have hq : 3/4 ≤ q := by linarith [small_risk hd hl]
  have hu : 3 * Real.log (4/3) ≤ Real.log (1/δ) := by
    apply le_trans _ hl
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,← Real.log_pow]
    apply Real.log_le_log <;> norm_num
  have hv : Real.log (1/δ) - Real.log (4/3) ≤ Real.log (q/δ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hn : 0 ≤ Real.log (1/δ) - Real.log (4/3) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 4/3 by norm_num)]
  exact ⟨by linarith only [hu],mul_le_mul hq hv hn (by linarith)⟩

theorem appendix_B9 (x y : ι → ZMod 2) (j : Fin m)
    (C : X.Ledger) (hend : ∀ a, ∀ᵐ z ∂X.μ, ∃ H, endpoint C a z H)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hl : Real.log 17 ≤ Real.log (1/δ)) (hr : X.Reliable δ)
    (he : X.M.mulVec x = X.M.mulVec y)
    (hprev : ∀ i, (X.stage i).val < j.val → x i = y i)
    (hdiff : ∃ i, (X.stage i).val = j.val ∧ x i ≠ y i) :
    let q := X.μ.real (X.G x j.val)
    Real.log (1/δ) / 2 ≤ 3/4 * (Real.log (1/δ) - Real.log (4/3)) ∧
    3/4 * (Real.log (1/δ) - Real.log (4/3)) ≤ q * Real.log (q/δ) ∧
    q * Real.log (q/δ) ≤ Real.log 7 * ∑ i ∈ changed X x y j, C.meanQueries x i := by
  have hq := X.success_mass hr x j.val (by omega)
  obtain ⟨h1,h2⟩ := intermediate hd hl hq
  refine ⟨h1,h2,?_⟩
  obtain ⟨ha,hb⟩ := appendix_B8 X x y j C hend hr he hprev hdiff
  let D := changed X x y j
  have hn : Measurable (fun z => ∑ i ∈ D, C.queries x z i) :=
    Finset.measurable_sum _ fun i _ => C.measurable_count x i
  have hI := C.queries_integrable hw hg.le hK x
  have hi : Integrable (fun z => ((∑ i ∈ D, C.queries x z i : ℕ):ℝ)) X.μ := by
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ (fun i _ => hI i)
  have ht : 0 < X.μ.real (X.G x j.val) := by linarith [small_risk hd hl]
  apply (log_count_lower hn _ hi.integrableOn ht hd (ha.trans hb)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.log_pos (by norm_num : (1:ℝ)<7)).le
  apply (setIntegral_le_integral hi (Eventually.of_forall fun _ => Nat.cast_nonneg _)).trans
  simp only [Nat.cast_sum,Ledger.meanQueries]
  exact (integral_finsetSum _ (fun i _ => hI i)).le

end Residual

end
end PaperMath.Bridge
