module

public import PaperMath.Common.RankSumLogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Convex.Integral

/-! E.5: averaging completed-prefix communication over an arbitrary probability
space of private random tapes, including tapes with no completed world. -/
@[expose] public section
namespace PaperMath.CommunicationAveraging
noncomputable section
open MeasureTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_completion {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ)
    (hgb : ∀ᵐ ω ∂μ, 0 ≤ g ω ∧ g ω ≤ 1) : Integrable g μ := by
  apply (integrable_const (1 : ℝ)).mono' hg
  filter_upwards [hgb] with ω hω
  simpa only [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2

theorem integrable_completion_log {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ)
    (hgb : ∀ᵐ ω ∂μ, 0 ≤ g ω ∧ g ω ≤ 1) :
    Integrable (fun ω => g ω * Real.log (g ω)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (Real.continuous_mul_log.comp_aestronglyMeasurable hg)
  filter_upwards [hgb] with ω hω
  have hlo := Real.negMulLog_le_one_sub_self hω.1
  have hhi := Real.negMulLog_nonneg hω.1 hω.2
  simp only [Real.negMulLog_eq_neg] at hlo hhi
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem completed_communication_average {g cost : Ω → ℝ}
    (hg : AEStronglyMeasurable g μ) (hgb : ∀ᵐ ω ∂μ, 0 ≤ g ω ∧ g ω ≤ 1)
    (hc : Integrable cost μ) (b : ℕ)
    (hpoint : ∀ᵐ ω ∂μ, g ω * b + g ω * Real.logb 2 (g ω) ≤ cost ω) :
    (∫ ω, g ω ∂μ) * b + (∫ ω, g ω ∂μ) * Real.logb 2 (∫ ω, g ω ∂μ) ≤
      ∫ ω, cost ω ∂μ := by
  have hgi := integrable_completion hg hgb
  have hgli := integrable_completion_log hg hgb
  have hj := Real.convexOn_mul_log.map_integral_le
    Real.continuous_mul_log.continuousOn isClosed_Ici
    (hgb.mono fun _ h => h.1) hgi hgli
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmon := integral_mono_ae ((hgi.mul_const (b : ℝ)).add (hgli.div_const (Real.log 2))) hc
    (hpoint.mono (by intro ω h; simpa only [Pi.add_apply, Real.logb, mul_div_assoc] using h))
  simp only [Pi.add_apply] at hmon
  rw [integral_add (hgi.mul_const _) (hgli.div_const _), integral_mul_const,
    integral_div] at hmon
  have hd := div_le_div_of_nonneg_right hj (le_of_lt hlog)
  simp only [Real.logb, ← mul_div_assoc]
  linarith

theorem logb_completion_lower {g : ℝ} (hg : (7 : ℝ) / 8 ≤ g) :
    -(1 : ℝ) / 4 ≤ Real.logb 2 g := by
  have hg0 : 0 < g := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
  have h78 : Real.log ((7 : ℝ) / 8) = -Real.log ((8 : ℝ) / 7) := by
    rw [show (7 : ℝ) / 8 = ((8 : ℝ) / 7)⁻¹ by norm_num, Real.log_inv]
  have hm := Real.log_le_log (show (0 : ℝ) < 7 / 8 by norm_num) hg
  unfold Real.logb
  apply (le_div_iff₀ hlog2).mpr
  rw [h78] at hm
  linarith [PaperMath.two_thirds_lt_log_two]

theorem half_rank_le_completed {g : ℝ} (hg : (7 : ℝ) / 8 ≤ g) (b : ℕ) :
    (b : ℝ) / 2 ≤ max 0 (g * b + g * Real.logb 2 g) := by
  by_cases hb : b = 0
  · simp [hb]
  · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
    have hg0 : 0 ≤ g := by linarith
    have hl := logb_completion_lower hg
    have hmul := mul_le_mul_of_nonneg_left hl hg0
    have hprod := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ (b : ℝ) - 1 / 4 by linarith)
    apply le_trans _ (le_max_right _ _)
    nlinarith

theorem half_rank_le_average {g cost : Ω → ℝ}
    (hg : AEStronglyMeasurable g μ) (hgb : ∀ᵐ ω ∂μ, 0 ≤ g ω ∧ g ω ≤ 1)
    (hc : Integrable cost μ) (hcn : ∀ᵐ ω ∂μ, 0 ≤ cost ω) (b : ℕ)
    (hpoint : ∀ᵐ ω ∂μ, g ω * b + g ω * Real.logb 2 (g ω) ≤ cost ω)
    (hsuccess : (7 : ℝ) / 8 ≤ ∫ ω, g ω ∂μ) :
    (b : ℝ) / 2 ≤ ∫ ω, cost ω ∂μ := by
  exact (half_rank_le_completed hsuccess b).trans
    (max_le (integral_nonneg_of_ae hcn) (completed_communication_average hg hgb hc b hpoint))

/-- The extended-valued version also covers infinite expected communication. -/
theorem half_rank_le_lintegral {g : Ω → ℝ} {cost : Ω → ℝ≥0∞}
    (hg : AEStronglyMeasurable g μ) (hgb : ∀ᵐ ω ∂μ, 0 ≤ g ω ∧ g ω ≤ 1)
    (b : ℕ)
    (hpoint : ∀ᵐ ω ∂μ, ENNReal.ofReal (g ω * b + g ω * Real.logb 2 (g ω)) ≤ cost ω)
    (hsuccess : (7 : ℝ) / 8 ≤ ∫ ω, g ω ∂μ) :
    ENNReal.ofReal ((b : ℝ) / 2) ≤ ∫⁻ ω, cost ω ∂μ := by
  let lower : Ω → ℝ := fun ω => max 0 (g ω * b + g ω * Real.logb 2 (g ω))
  have hi : Integrable lower μ := by
    have hi' := (integrable_completion hg hgb).mul_const (b : ℝ)
    have hl' := (integrable_completion_log hg hgb).div_const (Real.log 2)
    apply ((integrable_const (0 : ℝ)).sup (hi'.add hl')).congr
    exact Filter.Eventually.of_forall (fun ω => by
      simp only [lower, Real.logb, mul_div_assoc, Pi.sup_apply, Pi.add_apply])
  have hn : ∀ᵐ ω ∂μ, 0 ≤ lower ω := Filter.Eventually.of_forall (fun _ => le_max_left _ _)
  have hb := half_rank_le_average hg hgb hi hn b
    (Filter.Eventually.of_forall (fun _ => le_max_right _ _)) hsuccess
  calc
    ENNReal.ofReal ((b : ℝ) / 2) ≤ ENNReal.ofReal (∫ ω, lower ω ∂μ) := ENNReal.ofReal_le_ofReal hb
    _ = ∫⁻ ω, ENNReal.ofReal (lower ω) ∂μ := ofReal_integral_eq_lintegral_ofReal hi hn
    _ ≤ ∫⁻ ω, cost ω ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hpoint] with ω hω
      simpa only [lower, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_right] using hω

end
end PaperMath.CommunicationAveraging
