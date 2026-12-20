module

public import PaperMath.Common.NarrowMajority

/-! H.21–22. Exact odd majorities, valid also at constant confidence.
The count bound is pathwise and includes any failed submission. -/
@[expose] public section
namespace PaperMath.BoundedBlock
noncomputable section
variable {R : ℕ} {δ : ℝ}

theorem at_least_four (hR : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) :
    4 ≤ Real.log ((R:ℝ)/δ) := by
  have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2^7)
    (show (2:ℝ)^7 ≤ (R:ℝ)/δ from (le_div_iff₀ hd).mpr (by linarith))
  rw [Real.log_pow] at hl
  push_cast at hl
  linarith [two_thirds_lt_log_two]

theorem appendix_H21 (hR : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) :
    let a := Real.log ((R:ℝ)/δ)
    Real.exp (-(samples R δ:ℝ)/32) ≤ Real.exp (-(exponent R δ:ℝ)) ∧
    Real.exp (-(exponent R δ:ℝ)) ≤ δ/R ∧
    (exponent R δ:ℝ) ≤ a/Real.log 2 + 1 ∧ a/Real.log 2 + 1 ≤ 3*a/2 + 1 ∧
    (samples R δ:ℝ) ≤ 48*a + 33 ∧ (samples R δ:ℝ) ≤ 64*a := by
  dsimp only
  have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ha := at_least_four hR hd he
  have hs := Real.logb_nonneg (by norm_num : (1:ℝ)<2)
    (show 1 ≤ (R:ℝ)/δ from (le_div_iff₀ hd).mpr (by linarith))
  have hb : Real.log ((R:ℝ)/δ) ≤ exponent R δ := by
    apply le_trans _ (Nat.le_ceil _)
    rw [Real.logb,le_div_iff₀ hp]
    exact mul_le_of_le_one_right (by linarith) (by linarith [Real.log_two_lt_d9])
  have ht : (exponent R δ:ℝ) ≤ Real.log ((R:ℝ)/δ)/Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one hs).le
  have hu : Real.log ((R:ℝ)/δ)/Real.log 2 + 1 ≤ 3*Real.log ((R:ℝ)/δ)/2 + 1 := by
    apply add_le_add_left
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
      (show 0 ≤ Real.log ((R:ℝ)/δ) by linarith)]
  refine ⟨Real.exp_le_exp.mpr ?_,?_,ht,hu,?_,?_⟩
  · unfold samples; push_cast; linarith
  · apply (Real.exp_le_exp.mpr (neg_le_neg hb)).trans_eq
    rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]
  · unfold samples; push_cast; linarith
  · unfold samples; push_cast; linarith

end
end PaperMath.BoundedBlock

namespace PaperMath.Fees.Workflow
noncomputable section
open BoundedBlock Observation
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)
local instance (stage : ι → Fin m) (j : Fin m) : DecidableEq (Block stage j) :=
  Classical.decEq _

set_option maxHeartbeats 800000 in
theorem singleton_upper (he' : W.δ ≤ 1/8) :
    let n := samples (Fintype.card ι) W.δ
    (∀ u : Record W.stage n, (calls W.stage n u:ℝ) ≤ 64 * Fintype.card ι * Real.log ((Fintype.card ι:ℝ)/W.δ)) ∧
    (∀ x : ι → ZMod 2, (∑ u, law W.stage W.p x n u *
      if ∃ j, u.2 j = false then 1 else 0) ≤ W.δ) ∧
    (∀ x : ι → ZMod 2, (∑ u, law W.stage W.p x n u *
      if output W.stage n u = x then 0 else 1) ≤ W.δ) ∧
    worst (majorityProfile W.stage W.p W.δ W.w) ≤
      64 * W.w * Fintype.card ι * Real.log ((Fintype.card ι:ℝ)/W.δ) := by
  let n := samples (Fintype.card ι) W.δ
  have h0 (i) : 0 ≤ W.p i := by linarith [(W.noise i).1]
  have h1 (i) : W.p i ≤ 3/8 := (W.noise i).2
  obtain ⟨h1',h2',_,_,_,hn⟩ := appendix_H21 W.large W.δpos he'
  have he : (Fintype.card ι:ℝ) * Real.exp (-(n:ℝ)/32) ≤ W.δ :=
    (mul_le_mul_of_nonneg_left (h1'.trans h2') (Nat.cast_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (by have := W.large; positivity))
  have hc (u : Record W.stage n) : (calls W.stage n u:ℝ) ≤ 64 * Fintype.card ι * Real.log ((Fintype.card ι:ℝ)/W.δ) := by
    have ht := Nat.cast_le (α := ℝ) |>.mpr (calls_le_cap W.stage n u)
    rw [Nat.cast_mul] at ht
    apply ht.trans
    exact (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans_eq (by ring)
  refine ⟨hc,?_,fun x => (output_error_le _ _ h0 h1 x _ (samples_pos _ _)).trans he,?_⟩
  · intro x
    have hs := (chain_error_le W.stage W.p h0 h1 x n (samples_pos _ _)).trans he
    rw [law_expect]
    convert hs using 1
    apply congrArg (FiniteStageChain.expect (blockLaw W.stage W.p x n))
    funext s
    dsimp only [FiniteStageChain.failed,feedbackArray,n]
    congr 1
  · apply (worst_le _).mpr
    intro x _
    have hnon := law_nonneg W.stage W.p h0 (fun i => by linarith [h1 i]) x n
    unfold majorityProfile
    calc
      _ ≤ ∑ u, law W.stage W.p x n u * (W.w * (64 * Fintype.card ι * Real.log ((Fintype.card ι:ℝ)/W.δ))) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hc u) W.wpos.le) (hnon u)
      _ = _ := by rw [← Finset.sum_mul,law_sum,one_mul]; ring

end
end PaperMath.Fees.Workflow
