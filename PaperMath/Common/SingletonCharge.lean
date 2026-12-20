module

public import PaperMath.Common.UninformedLimit
public import PaperMath.Common.UninformedFailure
public import PaperMath.Common.AcquisitionRatio

/-! H.15–H.20. Flipping one coordinate permutes the uniform worlds.
The wrong-submission probabilities therefore sum to at most the
mass of the disjoint first failures. All calls are actual ledger calls. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Transcript Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

def penalty (x : ι → ZMod 2) (i : ι) :=
  X.μ.real (X.firstFailure (changeBit i x) (X.stage i))

theorem appendix_H15 (hM : X.M = 0) (x : ι → ZMod 2) (i : ι) :
    (∫ z in X.G x (X.stage i).val,
      (1/7:ℝ)^X.calls x (X.stage i).val z i ∂X.μ) ≤ X.penalty x i := by
  let y := changeBit i x
  have hc (k : ι) (hn : observedBits x k ≠ observedBits y k) :
      decide (k = i) = true :=
    decide_eq_true (Classical.byContradiction fun h => hn ((observedBits_eq_iff x y k).mpr (change_other x i k h)))
  have h := X.P.stopped_choice X.privateA X.privateE X.nonnegative X.le_one X.measurable
    (X.M.mulVec x) (X.answer x) (X.stage i).val (observedBits x) (observedBits y)
    (fun k => decide (k = i)) hc X.low X.high
  apply le_trans _ (measureReal_mono (μ := X.μ) (X.alternate_failure hM x i))
  simp only [decide_eq_true_eq,Finset.sum_filter,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at h
  exact h

theorem appendix_H19 {δ : ℝ} (hs : Function.Bijective X.stage) (hrisk : X.Reliable δ) :
    (∑ x, ∑ i, X.penalty x i) ≤ Fintype.card (ι → ZMod 2) * δ := by
  let e := Equiv.ofBijective X.stage hs
  have he (i : ι) : (∑ x, X.penalty x i) =
      ∑ x, X.μ.real (X.firstFailure x (X.stage i)) :=
    Equiv.sum_comp (changeBit i) (fun x => X.μ.real (X.firstFailure x (X.stage i)))
  rw [Finset.sum_comm]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hb (x : ι → ZMod 2) :
      (∑ i, X.μ.real (X.firstFailure x (X.stage i))) ≤ δ :=
    le_trans (Equiv.sum_comp e (fun j => X.μ.real (X.firstFailure x j))).le
      (X.appendix_B52_failure hrisk x)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun x _ => hb x)

namespace Ledger
variable {X} (C : X.Ledger) {δ w γ K : ℝ}

theorem linear_charge (hM : X.M = 0) (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) (i : ι) {a : ℝ} (ha : 0 ≤ a) :
    7/8 * (a+1) - Real.log 7 * C.meanQueries x i ≤ Real.exp a * X.penalty x i := by
  let j := (X.stage i).val
  have hj : j ≤ m-1 := by have := (X.stage i).isLt; unfold j; omega
  have hf := C.prefix_integrable hw hg.le hK x j hj i
  have hl := integrated_support (X.measurable_calls x j i) (X.G x j) hf.integrableOn a
  have hq : 7/8 ≤ X.μ.real (X.G x j) :=
    (show (7:ℝ)/8 ≤ 1-δ by linarith).trans (X.success_mass hrisk x j hj)
  have hle : (∫ z in X.G x j, (X.calls x j z i:ℝ) ∂X.μ) ≤ C.meanQueries x i :=
    (setIntegral_le_integral hf (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)).trans
      (integral_mono_ae hf (C.queries_integrable hw hg.le hK x i) (C.prefix_le x j hj i))
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hq (by positivity))
    (mul_le_mul_of_nonneg_left hle (Real.log_pos (by norm_num : (1:ℝ)<7)).le)).trans
      (hl.trans (mul_le_mul_of_nonneg_left (X.appendix_H15 hM x i) (Real.exp_pos _).le))

end Ledger
end
end PaperMath.Observation.Experiment
