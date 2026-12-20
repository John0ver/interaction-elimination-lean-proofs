module

public import PaperMath.Common.PaidCutoff
public import PaperMath.Appendix.B1

/-! B.1–B.3 (equation numbers) and B.19. The empty public script uses
the same actual tapes as in B.2. It has compatibility probability one even
though the expert can abandon privately. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter Transcript.Protocol
open scoped Classical

theorem half_log_count {δ q : ℝ} (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ))
    (hq : 1/2 ≤ q) : Real.log (1/δ) / 4 ≤ q * Real.log (q/δ) := by
  have hq0 : 0 < q := by linarith
  have h2 : 2 * Real.log 2 ≤ Real.log (1/δ) := by
    apply le_trans _ hL
    rw [show (2:ℝ) = ↑(2:ℕ) by norm_num,← Real.log_pow]
    apply Real.log_le_log <;> norm_num
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hq
  rw [one_div,Real.log_inv] at hlog
  have hlarge : Real.log (1/δ) - Real.log 2 ≤ Real.log (q/δ) := by
    rw [one_div,Real.log_inv,Real.log_div hq0.ne' hd.ne']
    linarith
  have hp : 0 ≤ Real.log (q/δ) := by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right hq hp]

namespace Experiment
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) {w γ K δ : ℝ}

theorem first_comparison (hrisk : X.Reliable δ) (i : ι) (hi : (X.stage i).val = 0) :
    (∫ z in X.signed 0 0 [.completion], (1/7 : ℝ) ^ X.calls 0 0 z i ∂X.μ) ≤ δ := by
  let y := fun k : ι => if k = i then (1 : ZMod 2) else 0
  have hn : (0 : ι → ZMod 2) i ≠ y i := by simp [y]
  have ha : X.answer 0 0 ≠ X.answer y 0 :=
    fun h => hn ((blockAnswer_eq_iff X.stage X.u 0 y 0).mp h i hi)
  let D := currentDifference (fun k => (X.stage k).val) 0 (observedBits 0) (observedBits y)
  obtain ⟨hc,hD⟩ := X.P.local_difference _ X.localQueries 0 (observedBits 0) (observedBits y)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have h := X.P.signed_comparison X.privateA X.privateE X.nonnegative X.le_one X.measurable
    (X.M.mulVec 0) (X.M.mulVec y) (X.answer 0) (X.answer y) 0 0 le_rfl
    (observedBits 0) (observedBits y) D [.completion]
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) ha hc hD X.low X.high
  have hf : Finset.univ.filter (fun k => D k = true) = {i} := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [D,currentDifference,hi,y,observedBits]
    · simp [D,currentDifference,y,hk,observedBits]
  have hα : X.P.alpha X.privateE (X.answer 0) 0 [.completion] (X.M.mulVec y) = 1 := by
    simp [Rules.alpha, Rules.decodePrefix,completed,Rules.Compatible]
  rw [hα,one_mul,hf] at h
  simp only [Finset.sum_singleton] at h
  refine h.trans ((measureReal_mono ?_).trans (hrisk y))
  exact Set.compl_subset_compl.mpr (X.P.success_subset_earlier _ _ _ _ (Nat.zero_le _) _)

namespace Ledger
variable {X} (C : X.Ledger)

theorem first_count (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (i : ι) (hi : (X.stage i).val = 0)
    (hq : 1/2 ≤ X.μ.real (X.signed 0 0 [.completion])) :
    Real.log (1/δ) / 4 ≤ Real.log 7 * C.meanQueries 0 i := by
  have hf := C.prefix_integrable hw hg.le hK 0 0 (Nat.zero_le _) i
  have hq0 : 0 < X.μ.real (X.signed 0 0 [.completion]) := by linarith
  have hm := X.measurable_calls 0 0 i
  have h := log_count_lower hm _ hf.integrableOn hq0 hd (X.first_comparison hrisk i hi)
  refine (half_log_count hd hL hq).trans (h.trans (mul_le_mul_of_nonneg_left ?_
    (Real.log_pos (by norm_num : (1:ℝ)<7)).le))
  apply (setIntegral_le_integral hf (Eventually.of_forall fun _ => Nat.cast_nonneg _)).trans
  exact integral_mono_ae hf (C.queries_integrable hw hg.le hK 0 i) (C.prefix_le 0 0 (Nat.zero_le _) i)

theorem first_fee (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (i : ι) (hi : (X.stage i).val = 0) (hsmall : K / γ < 1/4) :
    w * Real.log (1/δ) / (4 * Real.log 7) ≤ K := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hq : 1/2 ≤ X.μ.real (X.signed 0 0 [.completion]) := by
    have hm := C.first_mass hw hg hK hrisk 0 (Nat.zero_lt_of_lt (X.stage i).isLt)
    linarith [small_risk hd hL]
  have h := C.first_count hw hg hK hd hL hrisk i hi hq
  have hc := (Finset.single_le_sum (f := C.meanQueries 0)
    (fun k _ => C.meanQueries_nonneg 0 k) (Finset.mem_univ i)).trans
      (C.meanQueries_le hw hg hK 0)
  rw [le_div_iff₀ hw] at hc
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc h7.le,mul_le_mul_of_nonneg_left h hw.le]

theorem appendix_B19 (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (i : ι) (hi : (X.stage i).val = 0) :
    min (1/4) (1/(8 * Real.log 7)) ≤ K/γ ∧
    (1:ℝ)/16 < min (1/4) (1/(8 * Real.log 7)) := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  constructor
  · by_cases hs : K/γ < 1/4
    · apply (min_le_right _ _).trans
      have h := C.first_fee hw hg hK hd hL hrisk i hi hs
      rw [div_le_iff₀ (by positivity)] at h
      rw [div_le_div_iff₀ (by positivity) hg]
      linarith
    · exact (min_le_left _ _).trans (le_of_not_gt hs)
  · apply lt_min (by norm_num)
    rw [lt_div_iff₀ (by positivity)]
    linarith [BSC.log_seven_lt_two]

end Ledger
end Experiment
end
end PaperMath.Observation
