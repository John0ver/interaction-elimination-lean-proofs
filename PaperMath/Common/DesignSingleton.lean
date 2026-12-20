module

public import PaperMath.Appendix.HPrice

/-! The consequence following H.22. A finite geometric-only approximation on zero-knowledge singleton stages forces a pointwise logarithmic confidence bound. The converse direction is a majority estimate. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

variable {W : Workflow ι ρ m} {S : Classes ι}
  (hM : W.M = 0) (hs : Function.Bijective W.stage)
  (he : W.δ ≤ 1/8) (hp : W.Matched) (h : Workflow.ContainsSolo W S)
  (hm : majorityProfile W.stage W.p W.δ W.w ∈ S.linear)

def lowerPrice : ℝ := 7 / (128 * Real.log 7)

theorem lowerPrice_pos : 0 < lowerPrice := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  unfold lowerPrice
  positivity

include hM hs he hp h hm

theorem singleton_ratio :
    let R := (Fintype.card ι:ℝ)
    W.phi = R ∧ W.psi = R ∧ S.ad = S.pre ∧ S.pre = S.lin ∧
    lowerPrice * (1 + Real.log R / W.L) ≤ S.ad / (W.γ * R) ∧
    S.ad / (W.γ * R) ≤ 128 * (1 + Real.log R / W.L) := by
  have hr : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by have := W.large; omega)
  have hn := mul_pos W.γpos hr
  obtain ⟨ha,hb,_,_⟩ := Workflow.appendix_H2 hM hs he h hm
  obtain ⟨hl,hu⟩ := Workflow.appendix_H13 hM hs he hp h hm
  obtain ⟨hf,hg⟩ := Workflow.null_geometry hM
  rw [← hb,← ha] at hu
  exact ⟨hf,hg,ha,hb,(le_div_iff₀ hn).mpr (by unfold lowerPrice; linarith only [hl]),
    (div_le_iff₀ hn).mpr (by linarith only [hu])⟩

theorem log_required {K : ℝ} (hk : S.ad ≤ K * W.γ * W.phi) :
    lowerPrice * Real.log (Fintype.card ι) ≤ K * W.L := by
  have hr : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by have := W.large; omega)
  have hl : 0 < W.L := lt_of_lt_of_le (by norm_num) (Acquisition.log_eight W.δpos he)
  obtain ⟨hf,_,_,_,ha,_⟩ := singleton_ratio hM hs he hp h hm
  rw [hf,mul_assoc] at hk
  have hy := ha.trans ((div_le_iff₀ (mul_pos W.γpos hr)).mpr hk)
  apply (div_le_iff₀ hl).mp
  rw [mul_div_assoc]
  linarith only [hy,lowerPrice_pos]

theorem log_suffices {K : ℝ} (hk : Real.log (Fintype.card ι) ≤ K * W.L) :
    S.lin ≤ (128 * (1+K)) * W.γ * W.psi := by
  have hr : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by have := W.large; omega)
  have hl : 0 < W.L := lt_of_lt_of_le (by norm_num) (Acquisition.log_eight W.δpos he)
  obtain ⟨_,hg,ha,hb,_,hu⟩ := singleton_ratio hM hs he hp h hm
  rw [← hb,← ha,hg,mul_assoc]
  apply (div_le_iff₀ (mul_pos W.γpos hr)).mp
  exact hu.trans (by linarith only [(div_le_iff₀ hl).mpr hk])

end
end PaperMath.Design
