module

public import PaperMath.Common.BridgeNoLesson
public import PaperMath.Appendix.H4
public import PaperMath.Appendix.JPartial

/-! Acquisition and confidence bounds at actual infima. The same no-discussion witness supplies nonemptiness even outside the main confidence regime. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Filter Topology Acquisition
variable {R : ℕ} {ρ : Type*} (W : Workflow (Fin R) ρ 1)

theorem acquisition_lower (h : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8)
    (hp : W.γ / 2 ≤ W.w * W.L) :
    W.γ * R / (8 * W.L) ≤ (classes W).ad ∧
    BCH.separation R / (32 * W.L) ≤ (classes W).ad / (W.γ * W.phi) :=
  Acquisition.appendix_H2 W h he hp _ (presented W) (available W he).2.2

theorem confidence_necessary (D : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ U : Workflow (Fin R) ρ 1,
      U.δ ≤ 1/8 → U.γ/2 ≤ U.w * U.L →
      (classes U).ad ≤ D * U.γ * F R →
      R * Real.log R ≤ 256 * Real.log 7 * (D+1) * (U.L * F R) ∧
      T R ≤ 512 * Real.log 7 * (D+1) * U.L := by
  filter_upwards [thin_eventually (D+1)] with R h
  intro U he hp hk
  exact product_of_infimum U he hp h (presented U) (available U he).2.2 hk

theorem confidence_sufficient (hm : rowSpace W.M = ⊤) (hp : W.Matched) (hl : 32*T R ≤ W.L) :
    let S := classes W
    small * W.γ * F R ≤ S.ad ∧ S.ad ≤ S.pre ∧
    S.pre ≤ D2.feeConstant * W.γ * F R := by
  rw [← full_geometry W hm]
  exact (theorem_31 W hp (sufficient_regime W hm hl)).1

theorem confidence_divergence {I : Type*} {l : Filter I} {r : I → ℕ} {σ : I → Type*}
    (U : ∀ i, Workflow (Fin (r i)) (σ i) 1) (hr : Tendsto r l atTop)
    (he : ∀ i, (U i).δ ≤ 1/8) (hp : ∀ i, (U i).γ/2 ≤ (U i).w * (U i).L)
    (hl : Tendsto (fun i => (U i).L / T (r i)) l (𝓝 0)) :
    Tendsto (fun i => (classes (U i)).ad / ((U i).γ * F (r i))) l atTop :=
  divergence U _ hr he hp (fun i => presented (U i)) (fun i => (available (U i) (he i)).2.2) hl

open BCH BCH.Code RankLesson in
theorem partial_obstruction (D : ℝ) (hd : 0 < D) :
    ∀ᶠ r : ℕ in atTop, ∀ (C : Code r) (W : Workflow (Fin r) (Fin C.h) 1),
      W.M = C.H → W.δ = 1/8 → W.Matched →
        D * W.γ * (W.psi + r * Real.log (W.L+1) / W.L) < (classes W).ad := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [rank_eventually,eventually_large (by norm_num : (0:ℝ)<1/4),
    h.eventually (eventually_gt_atTop (3072 * Real.log 7 * D))] with r hb hr hl
  intro C W hM hw hp
  have hh : (W.M.rank:ℝ) ≤ (r:ℝ)^(1-(1:ℝ)/4) := hM.symm ▸ (hb C).1
  have ha := (appendix_J45 (by norm_num) hr hh hw hp).1
  have he : 0 < W.L := lt_of_lt_of_le (by norm_num) (log_eight W.δpos hw.le)
  have hg := W.γpos
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by have := hr.1; omega)
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  change 3072 * Real.log 7 * D < Real.log r at hl
  rw [Workflow.psi,OneBlock.psi,hM]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (C.extra_term W.L he) (mul_pos hd hg).le)
  apply lt_of_lt_of_le _ ha
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hl (mul_pos hg hr')]

end
end PaperMath.Bridge
