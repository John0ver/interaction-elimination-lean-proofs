module

public import PaperMath.Common.BridgeAcquisition

/-! H.3–H.4. The family consequences with a common positive constant and the smaller square-root obstruction at the actual infimum. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Filter Topology Acquisition

namespace Confidence

theorem sublinear_F : Tendsto (fun R : ℕ => F R / R) atTop (𝓝 0) := by
  have h := BCH.sublinear_scale.const_mul 4
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with R hR
    exact div_nonneg (F_pos hR).le (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with R hR
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (geometry hR).2.2 (Nat.cast_nonneg _)

variable {I : Type*} {l : Filter I} {r : I → ℕ} {σ : I → Type*}
  (U : ∀ i, Workflow (Fin (r i)) (σ i) 1) (hr : Tendsto r l atTop)
  (he : ∀ i, (U i).δ ≤ 1/8) (hp : ∀ i, (U i).γ/2 ≤ (U i).w * (U i).L)
include hr he hp

/-- The expert's row space can vary along the family. The positive
constant depends only on the fixed fee factor, even for an unattained infimum. -/
theorem necessary_family {D : ℝ} (hD : 0 < D)
    (hk : ∀ᶠ i in l, (classes (U i)).ad ≤ D * (U i).γ * F (r i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l,
      c * r i * Real.log (r i) ≤ (U i).L * F (r i) ∧
      c * T (r i) ≤ (U i).L ∧
      c * Real.sqrt ((r i:ℝ) * Real.log (r i)) ≤ (U i).L := by
  let a := Real.log 7 * (D+1)
  have ha : 0 < a := mul_pos (Real.log_pos (by norm_num)) (by positivity)
  refine ⟨1/(2560*a),by positivity,?_⟩
  filter_upwards [hr.eventually (thin_eventually (D+1)),hk] with i ht hi
  have hR : 16 ≤ r i := by simpa using (U i).large
  obtain ⟨h1,h2⟩ := product_of_infimum (U i) (he i) (hp i) ht (presented (U i))
    (available (U i) (he i)).2.2 hi
  have h3 : 0 ≤ (U i).L := le_trans (by norm_num) (log_eight (U i).δpos (he i))
  have h4 : 0 ≤ F (r i) := (F_pos (by omega)).le
  have h5 := mul_nonneg ha.le h3
  have h6 := mul_nonneg ha.le (mul_nonneg h3 h4)
  have h7 := sqrt_scale hR
  rw [div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (by positivity)]
  unfold a at *
  exact ⟨by linarith only [h1,h6],by linarith only [h2,h5],by linarith only [h7,h2]⟩

theorem below_sqrt
    (hl : Tendsto (fun i => (U i).L / Real.sqrt (r i * Real.log (r i))) l (𝓝 0)) :
    Tendsto (fun i => (classes (U i)).ad / ((U i).γ * F (r i))) l atTop :=
  sqrt_divergence U _ hr he hp (fun i => presented (U i))
    (fun i => (available (U i) (he i)).2.2) hl

end Confidence

end
end PaperMath.Bridge
