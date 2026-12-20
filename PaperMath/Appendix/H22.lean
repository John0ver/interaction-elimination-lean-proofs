module

public import PaperMath.Common.SingletonMajority

/-! H.22. The strict final comparison for the sample count, including
the smallest dimension and largest error in the stated range. -/
@[expose] public section
namespace PaperMath.BoundedBlock
noncomputable section
variable {R : ℕ} {δ : ℝ}

theorem log_ratio_128 (hR : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) :
    4 < Real.log 128 ∧ Real.log 128 ≤ Real.log ((R:ℝ)/δ) := by
  constructor
  · rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow]
    push_cast
    linarith only [two_thirds_lt_log_two]
  · have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))

theorem appendix_H22 (hR : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) :
    let a := Real.log ((R:ℝ)/δ)
    (exponent R δ:ℝ) ≤ a/Real.log 2 + 1 ∧ a/Real.log 2 + 1 ≤ 3*a/2 + 1 ∧
    (samples R δ:ℝ) ≤ 48*a + 33 ∧ 48*a + 33 < 64*a := by
  obtain ⟨_,_,ht,hu,hn,_⟩ := appendix_H21 hR hd he
  obtain ⟨hp,hl⟩ := log_ratio_128 hR hd he
  exact ⟨ht,hu,hn,by linarith only [hp,hl]⟩

end
end PaperMath.BoundedBlock
