module

public import PaperMath.Common.BridgeAllMain
public import PaperMath.Common.BridgeLimitedFull
public import PaperMath.Common.BridgeJDispatch

/-! Theorem 4.1 using Definition 2.1 at every stated confidence. The last comparison ranges over every admissible fixed-linear policy, also when its fee is infinite. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical ENNReal
open Fees Complete JIsolation Correction


namespace AllFees
variable {R : ℕ} {ρ : Type*}

theorem theorem_41 (W : Workflow (Fin R) ρ 1) (hf : rowSpace W.M = ⊤)
    (he : W.δ ≤ 1/8) (hp : 1/2 ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ 2) :
    let A := (R:ℝ) * Real.log (W.L+1) / W.L
    let U := W.γ * (fullF R + A)
    let V := W.γ * (G R + A)
    let N := hardCap R W.L
    (U / 2^15 ≤ (cost W .ongoing).toReal ∧
      (cost W .ongoing).toReal ≤ (cost W .initial).toReal ∧
      (cost W .initial).toReal ≤ 2^46 * U) ∧
    (V / 2^13 ≤ (cost W .linear).toReal ∧ (cost W .linear).toReal ≤ 2^46 * V) ∧
    realizes W .initial (2^46 * U) N ∧ realizes W .linear (2^46 * V) N := by
  have hm := (matched_iff W).mpr hp
  obtain ⟨h₁,h₂,_⟩ := Full.theorem_41 W hf he hm
  obtain ⟨⟨f,hf',hfu⟩,⟨g,hg,hgu⟩⟩ := Full.capped_witnesses W hf he hm
  dsimp only
  rw [(finite W .ongoing).2,(finite W .initial).2,(finite W .linear).2]
  exact ⟨h₁,h₂,realizes_initial hf' ((worst_le f).mpr hfu),
    realizes_linear hg ((worst_le g).mpr hgu)⟩

theorem identity_full (W : Workflow (Fin R) (Fin R) 1) (h : W.M = 1) :
    rowSpace W.M = ⊤ := by
  rw [h]
  apply Submodule.eq_top_of_finrank_eq
  rw [rowSpace,← Matrix.rank_eq_finrank_span_row,Matrix.rank_one,Module.finrank_pi]

theorem linear_comparison (W : Workflow (Fin R) ρ 1) (hf : rowSpace W.M = ⊤)
    (he : W.δ ≤ 1/8) (hp : W.Matched) (hl : Real.log R ≤ W.L) :
    ∃ P : Admissible W, Nonempty P.Linear ∧
      (∀ b x z, ∃ H, endpoint (P.C b) x z H ∧
        (((P.C b).reads x z).length : ℝ) ≤ hardCap R W.L) ∧
      P.value ≤ ENNReal.ofReal (2^59 * (cost W .linear).toReal) ∧
      ∀ Q : Admissible W, Nonempty Q.Linear → P.value ≤ 2^59 * Q.value := by
  obtain ⟨_,P,_,_,_,_,⟨D,hD,⟨K⟩⟩,_,_,hc,ht⟩ :=
    Full.power_linear_comparison W hf he hp hl
  refine ⟨D.raw,⟨D.rawLinear K⟩,hD,?_,?_⟩
  · rw [D.raw_value,(finite W .linear).2]
    exact ENNReal.ofReal_le_ofReal hc
  · intro Q hQ
    by_cases h : Q.value = ∞
    · rw [h,ENNReal.mul_top (by norm_num)]; exact le_top
    rw [D.raw_value,Q.value_ofReal h]
    have ha := ENNReal.ofReal_le_ofReal
      (ht _ (from_admissible (k := .linear) hQ h))
    rw [ENNReal.ofReal_mul (by positivity)] at ha
    simpa using ha

end AllFees

end
end PaperMath.Bridge
