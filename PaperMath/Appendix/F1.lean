module

public import PaperMath.Common.FixedPerformance

/-! Proposition F.1. The lesson keeps the lifted BCH checks themselves.
The lower argument applies to any admissible fixed-linear competitor. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open FixedLesson LinearStageExecution Observation
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

theorem nullity_lesson [Fintype ρ] (hp : W.Access (W.d + W.uSum)) :
    ∃ (D : W.Lifts) (P : W.Scheme (W.checkFamily D)), W.Performance P (W.d + W.uSum) := by
  obtain ⟨D⟩ := W.family_exists
  have hd : 0 ≤ W.d := deficiency_nonneg _
  exact ⟨D,W.build_lesson (by linarith [W.one_le_uSum]) hp (W.checkFamily D)
    (W.checkFamily_legal D) (by linarith [W.checkFamily_cost D])⟩

theorem U_pos : 0 < W.uSum := lt_of_lt_of_le zero_lt_one W.one_le_uSum

theorem nullity_ratio {k K : ℝ} (hl : W.γ * W.uSum / 1024 ≤ k)
    (hu : K ≤ constant * W.γ * (W.d + W.uSum)) :
    K ≤ (1024 * constant * (1 + W.d / W.uSum)) * k := by
  have hu0 := W.U_pos
  have hd : 0 ≤ W.d := deficiency_nonneg _
  have hc := constant_pos
  have hm : 0 ≤ 1024 * constant * (1 + W.d / W.uSum) := by positivity
  apply hu.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hm)
  exact le_of_eq (by field_simp; ring)

theorem nullity_ratio_bounded {B k K : ℝ} (hd : W.d ≤ B * W.uSum)
    (hl : W.γ * W.uSum / 1024 ≤ k) (hu : K ≤ constant * W.γ * (W.d + W.uSum)) :
    K ≤ (1024 * constant * (1 + B)) * k := by
  have hk := (show 0 ≤ W.γ * W.uSum / 1024 from
    div_nonneg (mul_nonneg W.γpos.le W.U_pos.le) (by norm_num)).trans hl
  exact (W.nullity_ratio hl hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((div_le_iff₀ W.U_pos).mpr hd))
      (mul_nonneg (by norm_num) constant_pos.le)) hk)

theorem appendix_F1 [Fintype ρ] (hp : W.Access (W.d + W.uSum)) :
    0 < constant ∧
    ∃ (D : W.Lifts) (P : W.Scheme (W.checkFamily D)),
      W.Performance P (W.d + W.uSum) ∧
      (∀ (f : Profile ι) (b : Bool), W.LinearPresentation f b →
        W.γ * W.uSum / 1024 ≤ worst f ∧
        worst (W.schemeProfile P) ≤ (1024 * constant * (1 + W.d / W.uSum)) * worst f) ∧
      ∀ S : Classes ι, W.Presented S → S.linear.Nonempty →
        W.γ * W.uSum / 1024 ≤ S.lin ∧
        worst (W.schemeProfile P) ≤ (1024 * constant * (1 + W.d / W.uSum)) * S.lin := by
  obtain ⟨D,P,hP⟩ := W.nullity_lesson hp
  have hu := Performance.worst_le W hP
  refine ⟨constant_pos,D,P,hP,?_,?_⟩
  · intro f b T
    have hl := T.U_lower hp.2.1.1 hp.1
    exact ⟨hl,W.nullity_ratio hl hu⟩
  · intro S hs hne
    have hl := appendix_F27 hp.2.1.1 hp.1 S hs hne
    exact ⟨hl,W.nullity_ratio hl hu⟩

end
end PaperMath.Fees.Workflow
