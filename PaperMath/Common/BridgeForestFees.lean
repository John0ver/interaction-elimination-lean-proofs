module

public import PaperMath.Common.BridgeExamples
public import PaperMath.Common.BridgeRoundedTable

/-! N.14–N.17. Dyadic parameters, ratio of the two lower bounds and the attained fee comparison for the actual classes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees


open Relational
namespace ForestFees
open BCH Masked
variable {m r : ℕ} {γ : ℝ} (T : Forest r (Relational.count r))
  (P : Mask m r (Fin (r - Relational.count r))) (B : Setup m r γ)

/-- Compare the two stated lower bounds themselves. Both denominators
are strictly positive, including at width 16. -/
theorem separation :
    let W := B.job T.Q P
    let low := W.w * W.L / (2 * Real.log 7) * W.residual
    0 < low ∧
    small / 8 * (r:ℝ)^((1:ℝ)/4) ≤ small * γ * W.phi / low ∧
    small * γ * W.phi / low ≤ (classes W).ad / low := by
  intro W low
  have hq : 0 < Relational.count r := (Relational.size B.wide).1
  have hm : 0 < m := B.blocks
  have hg := B.positive
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have h : 0 < low := by
    dsimp only [low,W]
    rw [T.residual_term P B]
    positivity
  refine ⟨h,(le_div_iff₀ h).mpr ?_,div_le_div_of_nonneg_right (cost_N3 T P B).1 h.le⟩
  rw [← fourth_eq]
  exact T.gap P B

/-- The fixed profile witnessing the upper bound comes from a
record-only lesson with the same per-world guarantee. -/
theorem attained :
    let W := B.job T.Q P
    let S := classes W
    small / 4 * γ * ((m:ℝ) * Real.sqrt r) ≤ S.ad ∧
    small * γ * W.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧
    ∃ f ∈ (Limited.product W).initial, S.pre ≤ worst f ∧
      worst f ≤ D2.feeConstant * γ * W.phi := by
  intro W S
  have hp : W.Matched := B.matched_job _ _
  have hr : W.Regime := Or.inr (T.regime P B)
  obtain ⟨ha,hap,_,hl⟩ := cost_N3 T P B
  obtain ⟨⟨f,hf,hu⟩,_⟩ := CostTable.general W hp hr
  have hmem : f ∈ S.initial := (Limited.forget W _).2.1 hf
  refine ⟨hl,ha,hap,f,hf,Fees.upper (a := small * W.γ * W.phi) ?_ hmem,hu⟩
  intro g hg
  exact ((presented W).ongoing g (S.initial_ongoing hg)).some.lower hp.1 hr

theorem parameters (g : ℚ) (h : γ = (g:ℝ)) :
    let W := B.job T.Q P
    W.δ = ((1 / 2 ^ budget m r : ℚ) : ℝ) ∧
    W.w = ((g / budget m r : ℚ) : ℝ) ∧
    (∀ i, W.p i = ((1/4:ℚ):ℝ)) ∧ W.w * W.L / W.γ = Real.log 2 ∧
    1/2 ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ 2 := by
  intro W
  have he : W.w * W.L / W.γ = Real.log 2 := by
    change γ * price m r * L m r / γ = _
    rw [mul_assoc,price_eq B.blocks B.pos]
    have := B.positive
    field_simp
  refine ⟨(Relational.rational m r g).1,?_,?_,he,?_,?_⟩
  · change γ * price m r = _
    rw [h]
    exact (Relational.rational m r g).2
  · intro i
    change (1/4:ℝ) = _
    norm_num
  · rw [he]; linarith [two_thirds_lt_log_two]
  · rw [he]; linarith [Real.log_two_lt_d9]

end ForestFees

end
end PaperMath.Bridge
