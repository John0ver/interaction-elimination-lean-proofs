module

public import PaperMath.Common.BCHAsymptotic

/-! Integer choice of the number of components, including the lower
endpoint r = 16. Its fraction of the width tends to zero, whereas the
number of free component offsets tends to infinity. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open Filter Topology
variable {r : ℕ}

def fourth (r : ℕ) : ℝ := Real.sqrt (Real.sqrt r)
def count (r : ℕ) : ℕ := Nat.ceil (fourth r)

theorem fourth_eq (r : ℕ) : fourth r = (r:ℝ)^((1:ℝ)/4) := by
  rw [fourth,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem fourth_sq (r : ℕ) : fourth r ^ 2 = Real.sqrt r :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem two_le (hr : 16 ≤ r) : 2 ≤ fourth r := by
  have hh : (16:ℝ) ≤ r := by exact_mod_cast hr
  have ht : 4 ≤ Real.sqrt (r:ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith)
  exact (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)).mpr (by linarith)

theorem count_bounds (hr : 16 ≤ r) :
    fourth r ≤ count r ∧ (count r:ℝ) ≤ fourth r + 1 ∧
    fourth r + 1 ≤ Real.sqrt r ∧ (count r:ℝ) ≤ 2 * fourth r := by
  have h := two_le hr
  have hc : (count r:ℝ) < fourth r + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  exact ⟨Nat.le_ceil _,hc.le,by nlinarith [fourth_sq r],by linarith⟩

theorem count_le (hr : 16 ≤ r) : (count r : ℝ) ≤ Real.sqrt r :=
  (count_bounds hr).2.1.trans (count_bounds hr).2.2.1

theorem size (hr : 16 ≤ r) : 1 ≤ count r ∧ count r ≤ r := by
  have hh : (16:ℝ) ≤ r := by exact_mod_cast hr
  constructor
  · have ht := (two_le hr).trans (count_bounds hr).1
    exact_mod_cast (show (1:ℝ) ≤ count r by linarith)
  · exact_mod_cast (count_le hr).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))

theorem fourth_large : Tendsto fourth atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem count_large : Tendsto count atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [fourth_large.eventually (eventually_ge_atTop (n:ℝ))] with r h
  exact_mod_cast h.trans (show fourth r ≤ (count r:ℝ) from Nat.le_ceil _)

theorem count_fraction :
    Tendsto (fun r => (count r:ℝ) / r) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℕ => (Real.sqrt r)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 16] with r hr
  apply (div_le_div_of_nonneg_right (count_le hr) (Nat.cast_nonneg _)).trans
  have hp : 0 < r := by omega
  have hh := Real.sq_sqrt (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end
end PaperMath.Relational
