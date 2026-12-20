module

public import PaperMath.Common.BridgeRelative
public import PaperMath.Common.RelativeGap

/-! F.20–F.23. Comparing the actual infima and the literal-transmission fee. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson Relative BCH


namespace Baseline
variable {r : ℕ}

/-- F.20–F.23. Only the specified literal baseline is separated by
the growing factor. The linear to ongoing ratio has an upper bound. -/
theorem relative_ratios (m : ℕ) (hr : 16 ≤ r+1) :
    let W := job m hr
    let S := classes W
    let u := Real.sqrt (Real.logb 2 (((r+1:ℕ):ℝ)+1))
    0 < S.ad ∧ 1 ≤ S.lin / S.ad ∧ S.lin / S.ad ≤ 8 * constant / small * u ∧
    1 / (4 * constant) * separation (r+1) ≤ literalFee m hr / S.pre ∧
    1 / (4 * constant) * separation (r+1) ≤ literalFee m hr / S.lin := by
  intro W S u
  obtain ⟨C⟩ := code_exists r
  obtain ⟨B⟩ := code_exists (r+1)
  obtain ⟨hc,hf,hap,hpl,_,hu,_⟩ := relative m hr C B
  have hs := small_pos
  have hk := constant_pos
  have ha : 0 < S.ad := lt_of_lt_of_le (by positivity) (hc.trans hf)
  have hp : 0 < S.pre := ha.trans_le hap
  have hl : 0 < S.lin := hp.trans_le hpl
  refine ⟨ha,(one_le_div ha).mpr (hap.trans hpl),(div_le_iff₀ ha).mpr ?_,
    (le_div_iff₀ hp).mpr (literal_comparison m hr (hpl.trans hu)),
    (le_div_iff₀ hl).mpr (literal_comparison m hr hu)⟩
  apply hu.trans
  have he : W.uSum = ((m+1:ℕ):ℝ) * (Real.sqrt (r+1:ℕ) * u) := by
    rw [show W.uSum = _ from u_eq m hr,residualScale,Real.sqrt_mul (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hc.trans hf)
    (by unfold u; positivity : 0 ≤ 8 * constant / small * u))
  rw [he]
  field_simp
  ring

end Baseline

end
end PaperMath.Bridge
