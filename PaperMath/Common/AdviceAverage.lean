module

public import PaperMath.Common.AdviceCutoff

/-! Uniform-prior cutoff at sixteen times the actual expectation.
The strict integer overrun costs a factor 1/(t+1), so a zero
expectation causes no division by zero. -/
@[expose] public section
namespace PaperMath.Advice
noncomputable section

def cut (z : ℝ) := ⌈16*z⌉₊

theorem cut_upper {z : ℝ} (hz : 0 ≤ z) : (cut z : ℝ) ≤ 16*z + 1 :=
  (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*z)).le

theorem cutoff (z : ℝ) : z / ((cut z:ℝ)+1) ≤ 1/16 := by
  have h : 16*z ≤ (cut z:ℝ) := Nat.le_ceil _
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end
end PaperMath.Advice

namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open Transcript Transcript.Protocol Advice MeasureTheory
open scoped Classical
variable {ι ρ A E κ : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E 1} (C : X.Ledger)
  {keep : Public ι → Prop} {d δ : ℝ}

theorem markov_average (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (hd : 0 ≤ d) (hkeep : ∀ H, keep H ∨ 1 ≤ d * paidLength H)
    (hp : d = 0 ∨ C.FinitePaid) (hq : C.FiniteReads)
    (hdp : d * C.uniformPaid ≤ 1/16) :
    3/4 * Fintype.card (ι → ZMod 2) ≤
      ∑ x, ∫ z, X.retainedTest keep (cut C.uniformReads) x z ∂X.μ := by
  let t := cut C.uniformReads
  let M := (Fintype.card (ι → ZMod 2):ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    C.markov_world hrisk hd hkeep hp hq t x
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at h
  have h1 : (∑ x, C.meanPaid x) = C.uniformPaid * M :=
    (div_mul_cancel₀ _ hM.ne').symm
  have h2 : (∑ x, ∑ i, C.meanQueries x i) = C.uniformReads * M :=
    (div_mul_cancel₀ _ hM.ne').symm
  rw [h1,h2,mul_div_right_comm] at h
  change (3:ℝ)/4 * M ≤ ∑ x, ∫ z, X.retainedTest keep t x z ∂X.μ
  change M * (1-δ) ≤ _ at h
  have h3 : C.uniformReads / ((t:ℝ)+1) ≤ 1/16 := cutoff _
  linarith only [h,mul_le_mul_of_nonneg_right h3 hM.le,
    mul_le_mul_of_nonneg_right hdp hM.le,mul_le_mul_of_nonneg_right he hM.le]

theorem covered_success [Fintype κ] {g : E → κ → Public ι → Bool}
    (hr : 0 < (Fintype.card ι:ℝ)) (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (hc : X.Cover keep g) (hd : 0 ≤ d) (hkeep : ∀ H, keep H ∨ 1 ≤ d * paidLength H)
    (hp : d = 0 ∨ C.FinitePaid) (hq : C.FiniteReads)
    (hdp : d * C.uniformPaid ≤ 1/16) :
    3/4 ≤ Fintype.card κ * envelope (Fintype.card ι) (cut C.uniformReads) := by
  have h := (C.markov_average he hrisk hd hkeep hp hq hdp).trans (X.cover_limit hr hc _)
  rw [← mul_assoc] at h
  exact le_of_mul_le_mul_right h (Nat.cast_pos.mpr Fintype.card_pos)

theorem padded_success (hr : 0 < (Fintype.card ι:ℝ)) (he : δ ≤ 1/8)
    (hrisk : X.Reliable δ) (hp : C.FinitePaid) (hq : C.FiniteReads) :
    3/4 ≤ (2:ℝ)^(cut C.uniformPaid) * envelope (Fintype.card ι) (cut C.uniformReads) := by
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
  have h := C.covered_success hr he hrisk (X.scripts_cover b) hd hk (.inr hp) hq ht
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    using h

end
end PaperMath.Observation.Experiment.Ledger
