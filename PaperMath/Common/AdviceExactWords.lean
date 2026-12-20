module

public import PaperMath.Common.AdviceScripts
public import PaperMath.Common.AdviceFee

/-! H.25. For each exact script the integrated successful mass is bounded by the forced experiment. Sum this bound over lengths zero to b. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Advice MeasureTheory
variable {ι ρ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
variable (X : Experiment ι ρ A E 1) {b : ℕ}

theorem word_cover (s : Script b) :
    X.Cover (exactWord s) (fun _ (_ : Unit) => scripted s.2) := by
  intro x e L hL
  exact ⟨(),fun H hH => exact_recover s L H _ hL hH⟩

theorem per_word (hr : 0 < (Fintype.card ι:ℝ)) (s : Script b) (t : ℕ) :
    (∑ x, ∫ z, X.retainedTest (exactWord s) t x z ∂X.μ) ≤
      envelope (Fintype.card ι) t * Fintype.card (ι → ZMod 2) := by
  simpa using X.cover_limit hr (word_cover X s) t

theorem word_partition (b t : ℕ) (x : ι → ZMod 2) :
    (∫ z, X.retainedTest (capped b) t x z ∂X.μ) =
      ∑ s : Script b, ∫ z, X.retainedTest (exactWord s) t x z ∂X.μ := by
  rw [← integral_finsetSum _ fun s _ => X.test_integrable (exactWord s) t x]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => exact_partition b t _ _)

theorem union_scripts (hr : 0 < (Fintype.card ι:ℝ)) (b t : ℕ) :
    (∑ x, ∫ z, X.retainedTest (capped b) t x z ∂X.μ) ≤
      Fintype.card (Script b) * (envelope (Fintype.card ι) t * Fintype.card (ι → ZMod 2)) := by
  simp_rw [word_partition X b t]
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun s _ => per_word X hr s t)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

namespace Ledger
variable {X : Experiment ι ρ A E 1} (C : X.Ledger) {δ : ℝ}

theorem word_success (hr : 0 < (Fintype.card ι:ℝ)) (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (hp : C.FinitePaid) (hq : C.FiniteReads) :
    3/4 ≤ Fintype.card (Script (cut C.uniformPaid)) *
      envelope (Fintype.card ι) (cut C.uniformReads) := by
  let b := cut C.uniformPaid
  let d := 1/((b:ℝ)+1)
  have hd : 0 ≤ d := by unfold d; positivity
  have hk (H : Public ι) : capped b H ∨ 1 ≤ d * paidLength H := by
    by_cases h : paidLength H ≤ b
    · exact Or.inl h
    right
    rw [show d = 1/((b:ℝ)+1) from rfl,div_mul_eq_mul_div,one_mul,
      le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show b+1 ≤ paidLength H by omega)
  have ht : d * C.uniformPaid ≤ 1/16 := by
    rw [show d = 1/((b:ℝ)+1) from rfl,div_mul_eq_mul_div,one_mul]
    exact cutoff _
  have h := (C.markov_average he hrisk hd hk (.inr hp) hq ht).trans (X.union_scripts hr b _)
  rw [← mul_assoc] at h
  exact le_of_mul_le_mul_right h (Nat.cast_pos.mpr Fintype.card_pos)

theorem exact_H25 (hr : 0 < (Fintype.card ι:ℝ)) (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (hp : C.FinitePaid) (hq : C.FiniteReads) :
    let b := cut C.uniformPaid
    let t := cut C.uniformReads
    3/4 ≤ (2:ℝ)^(b+1) * envelope (Fintype.card ι) t ∧
    residual (Fintype.card ι) t ≤ (b+1:ℝ)*Real.log 2 + Real.log (4/3) := by
  intro b t
  have hc : (Fintype.card (Script b):ℝ) ≤ 2^(b+1) := by
    exact_mod_cast (script_card_lt b).le
  have hh := (C.word_success hr he hrisk hp hq).trans
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
  refine ⟨hh,?_⟩
  have hl := Real.log_le_log (by norm_num) hh
  rw [show (3:ℝ)/4 = (4/3:ℝ)⁻¹ by norm_num,Real.log_inv,
    envelope,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at hl
  push_cast at hl
  unfold t
  linarith only [hl]

theorem exact_H26 (hR : 16 ≤ Fintype.card ι) (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (hp : C.FinitePaid) (hq : C.FiniteReads) :
    let R : ℝ := Fintype.card ι
    let c := C.uniformPaid
    let n := C.uniformReads
    target R c ≤ R / Real.log 7 * max (Real.log (R/(2*denominator c))) 0 ∧
    R / Real.log 7 * max (Real.log (R/(2*denominator c))) 0 ≤ 16*n + 1 := by
  intro R c n
  have hr : 0 < R := Nat.cast_pos.mpr (by omega)
  have hc : 0 ≤ c := C.uniformPaid_nonneg
  obtain ⟨hd,hu⟩ := denom_bounds hc
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  refine ⟨mul_le_mul_of_nonneg_left (max_le_max (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left hr.le (by positivity) hu)) le_rfl) (by positivity),?_⟩
  apply le_trans (recover_time hr (Nat.cast_nonneg _) hd _) (cut_upper C.uniformReads_nonneg)
  apply (C.exact_H25 hr he hrisk hp hq).2.trans
  unfold denominator
  have hb : (cut c:ℝ) + 1 ≤ 16*c + 2 := by linarith only [cut_upper hc]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hb h2.le) _

theorem words_H23 (hR : 16 ≤ Fintype.card ι) (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (hp : C.FinitePaid) (hq : C.FiniteReads) :
    Fintype.card ι / Real.log 7 *
      max (Real.log (Fintype.card ι / (32*(C.uniformPaid+1)))) 0 ≤
      16*C.uniformReads+1 := by
  obtain ⟨hl,hh⟩ := C.exact_H26 hR he hrisk hp hq
  exact hl.trans hh

end Ledger

end
end PaperMath.Observation.Experiment
