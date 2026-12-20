module

public import PaperMath.Common.PrivateModel
public import PaperMath.Common.DesignSingleton
public import PaperMath.Common.BridgeNoLesson

/-! H.2 and H.13 directly for the infima of the given protocol model. No inclusion hypotheses on simulated strategies or majority profiles. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

open Fees Fees.Workflow BoundedBlock
variable {W : Workflow ι ρ m}

theorem equality (hM : W.M = 0) (he : W.δ ≤ 1/8) :
    (classes W).ad = (classes W).pre ∧ (classes W).pre = (classes W).lin :=
  (contains hM).equal hM (available W he).2.2

theorem singleton (hM : W.M = 0) (hs : Function.Bijective W.stage) (he : W.δ ≤ 1/8) :
    (classes W).ad = (classes W).pre ∧ (classes W).pre = (classes W).lin ∧
    7 * W.w * Fintype.card ι / (64 * Real.log 7) *
      Real.log (Fintype.card ι / W.δ) ≤ (classes W).ad ∧
    (classes W).lin ≤ 64 * W.w * Fintype.card ι * Real.log (Fintype.card ι / W.δ) := by
  obtain ⟨f,hf,hu⟩ := no_lesson W he
  obtain ⟨ha,hb⟩ := equality hM he
  obtain ⟨hl,_,_,hc⟩ := bounds (fun _ Z => Z.singleton_lower hM hs he) hf hu
  exact ⟨ha,hb,hl,hc⟩

theorem scale (hM : W.M = 0) (hs : Function.Bijective W.stage)
    (he : W.δ ≤ 1/8) (hp : W.Matched) :
    7 / (128 * Real.log 7) * W.γ * Fintype.card ι *
      (1 + Real.log (Fintype.card ι) / W.L) ≤ (classes W).ad ∧
    (classes W).lin ≤ 128 * W.γ * Fintype.card ι * (1 + Real.log (Fintype.card ι) / W.L) := by
  obtain ⟨_,_,hl,hu⟩ := singleton hM hs he
  obtain ⟨ha,hb⟩ := singleton_scale he hp
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  constructor
  · apply le_trans _ hl
    convert mul_le_mul_of_nonneg_left ha
      (by positivity : 0 ≤ 7 * Fintype.card ι / (64 * Real.log 7)) using 1 <;> ring
  · apply hu.trans
    convert mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ 64 * (Fintype.card ι:ℝ)) using 1 <;> ring

open Design
variable (hM : W.M = 0) (hs : Function.Bijective W.stage)
  (he : W.δ ≤ 1/8) (hp : W.Matched)
include hM hs he hp

theorem singleton_ratio :
    let R := (Fintype.card ι:ℝ)
    W.phi = R ∧ W.psi = R ∧ (classes W).ad = (classes W).pre ∧ (classes W).pre = (classes W).lin ∧
    lowerPrice * (1 + Real.log R / W.L) ≤ (classes W).ad / (W.γ * R) ∧
    (classes W).ad / (W.γ * R) ≤ 128 * (1 + Real.log R / W.L) := by
  have hr : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by have := W.large; omega)
  have hn := mul_pos W.γpos hr
  obtain ⟨ha,hb,_,_⟩ := singleton hM hs he
  obtain ⟨hl,hu⟩ := scale hM hs he hp
  obtain ⟨hf,hg⟩ := Workflow.null_geometry hM
  rw [← hb,← ha] at hu
  exact ⟨hf,hg,ha,hb,(le_div_iff₀ hn).mpr (by unfold lowerPrice; linarith only [hl]),
    (div_le_iff₀ hn).mpr (by linarith only [hu])⟩

theorem log_required {K : ℝ} (hk : (classes W).ad ≤ K * W.γ * W.phi) :
    lowerPrice * Real.log (Fintype.card ι) ≤ K * W.L := by
  have hr : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by have := W.large; omega)
  have hl : 0 < W.L := lt_of_lt_of_le (by norm_num) (Acquisition.log_eight W.δpos he)
  obtain ⟨hf,_,_,_,ha,_⟩ := singleton_ratio hM hs he hp
  rw [hf,mul_assoc] at hk
  have hy := ha.trans ((div_le_iff₀ (mul_pos W.γpos hr)).mpr hk)
  apply (div_le_iff₀ hl).mp
  rw [mul_div_assoc]
  linarith only [hy,lowerPrice_pos]

theorem log_suffices {K : ℝ} (hk : Real.log (Fintype.card ι) ≤ K * W.L) :
    (classes W).lin ≤ (128 * (1+K)) * W.γ * W.psi := by
  have hr : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by have := W.large; omega)
  have hl : 0 < W.L := lt_of_lt_of_le (by norm_num) (Acquisition.log_eight W.δpos he)
  obtain ⟨_,hg,ha,hb,_,hu⟩ := singleton_ratio hM hs he hp
  rw [← hb,← ha,hg,mul_assoc]
  apply (div_le_iff₀ (mul_pos W.γpos hr)).mp
  exact hu.trans (by linarith only [(div_le_iff₀ hl).mpr hk])

end
end PaperMath.Bridge.Private
