module

public import PaperMath.Common.AcquisitionAverage
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PaperMath.Appendix.B6Views

/-! H.3 and H.8–H.9, with the entropy of the first failure measured
in bits. No conditioning is required at a zero-probability failure. -/
@[expose] public section
namespace PaperMath.Acquisition
noncomputable section
open scoped Classical
variable {m R : ℕ} {δ p : ℝ}

def entropy (p : ℝ) := Real.binEntropy p / Real.log 2

def report (q : Fin m → ℝ) : Option (Fin m) → ℝ
  | none => 1 - ∑ i, q i
  | some j => q j

theorem appendix_H3 (q : Fin m → ℝ) (hq : ∀ i, 0 ≤ q i) (hm : 1 ≤ m)
    (hp : ∑ i, q i = p) (hd : p ≤ δ) (he : δ ≤ 1/8) :
    finiteEntropy (report q) / Real.log 2 =
      entropy p + p * (finiteEntropy (fun i => q i / p) / Real.log 2) ∧
    finiteEntropy (report q) / Real.log 2 ≤ entropy δ + δ * Real.logb 2 m := by
  have hn : 0 ≤ p := hp ▸ Finset.sum_nonneg fun i _ => hq i
  have hs : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : finiteEntropy (report q) =
      Real.binEntropy p + p * finiteEntropy (fun i => q i / p) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      finiteEntropy,Fintype.sum_option]
    simp only [report,hp]
    rcases hn.eq_or_lt with rfl|hp'
    · have hz : ∀ i, q i = 0 := fun i => le_antisymm
        ((Finset.single_le_sum (f := q) (fun j _ => hq j) (Finset.mem_univ i)).trans hp.le) (hq i)
      simp [hz]
    · have h (i) : Real.negMulLog (q i) =
          q i / p * Real.negMulLog p + p * Real.negMulLog (q i / p) :=
        (congrArg Real.negMulLog (mul_div_cancel₀ (q i) hp'.ne').symm).trans
          (Real.negMulLog_mul _ _)
      simp_rw [h,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
        ← Finset.sum_div,hp,div_self hp'.ne',one_mul,finiteEntropy]
      ring
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
    (show p ∈ Set.Icc (0:ℝ) 2⁻¹ from ⟨hn,by linarith⟩)
    (show δ ∈ Set.Icc (0:ℝ) 2⁻¹ from ⟨hn.trans hd,by linarith⟩) hd
  rw [ht,entropy,entropy,Real.logb]
  constructor
  · ring
  · rw [← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ hs.le
    apply add_le_add hmono
    have hm' := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
    apply le_trans _ (mul_le_mul_of_nonneg_right hd hm')
    rcases hn.eq_or_lt with rfl|hp'
    · simp
    · apply mul_le_mul_of_nonneg_left _ hp'.le
      simpa only [Fintype.card_fin] using finiteEntropy_le_log_card (fun i => q i / p)
        (fun i => div_nonneg (hq i) hp'.le) (by rw [← Finset.sum_div,hp,div_self hp'.ne'])

theorem entropy_bounds (hd : 0 < δ) (he : δ ≤ 1/8) : δ ≤ entropy δ ∧ entropy δ ≤ 1 := by
  have hs : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [entropy,le_div_iff₀ hs,div_le_iff₀ hs,one_mul]
  refine ⟨?_,Real.binEntropy_le_log_two⟩
  have hl := Real.log_le_log hd (show δ ≤ 2⁻¹ by linarith)
  rw [Real.log_inv] at hl
  have hn := Real.log_nonpos (show 0 ≤ 1-δ by linarith) (show 1-δ ≤ 1 by linarith)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog,Real.negMulLog]
  linarith only [mul_le_mul_of_nonneg_left hl hd.le,
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-δ by linarith) hn]

theorem log_quarter (hR : 16 ≤ R) : Real.logb 2 R ≤ (R:ℝ)/4 := by
  have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
  have ht := Real.log_le_sub_one_of_pos (show 0 < (R:ℝ)/2^4 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at ht
  norm_num at ht
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  linarith only [hr,ht,mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
    (show 0 ≤ (R:ℝ)/4-4 by linarith)]

theorem appendix_H9 (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) :
    21/32 * (R:ℝ) ≤ (7/8)*(R:ℝ) - (1/32)*R - 3 ∧
    (7/8)*(R:ℝ) - (1/32)*R - 3 ≤ (1-δ)*R - 2*entropy δ - δ*Real.logb 2 m - 1 := by
  have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
  have hl := (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmR)).trans (log_quarter hR)
  exact ⟨by linarith,by linarith only [(entropy_bounds hd he).2,
    mul_le_mul_of_nonneg_left hl hd.le,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg R)]⟩

end
end PaperMath.Acquisition
