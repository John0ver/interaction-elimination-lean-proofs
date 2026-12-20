module

public import PaperMath.Common.GraphScale
public import PaperMath.Common.BCHPrices

/-! L.9–L.10, L.14 and L.21–L.22. Exact dyadic choices at the total width. The comparison is uniform under common rescaling of both prices. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def β (r : ℕ) := 1024 * BCH.ell r ^ 2
def risk (r : ℕ) : ℝ := 1/2^β r
def price (r : ℕ) : ℝ := 1/β r
def L (r : ℕ) := Real.log (1/risk r)
def unitCost (r : ℕ) := (r:ℝ) / BCH.ell r
def scale (r : ℕ) := (r:ℝ) / Real.logb 2 ((r:ℝ)+1)

theorem graph_inputs (r : ℕ) : risk r = ((1/2^β r:ℚ):ℝ) ∧ price r = ((1/β r:ℚ):ℝ) := by
  simp [risk,price]

theorem risk_pos (r : ℕ) : 0 < risk r := by unfold risk; positivity
theorem beta_pos (hr : 1 ≤ r) : 0 < β r := by
  have := BCH.ell_pos hr
  unfold β
  positivity
theorem price_pos (hr : 1 ≤ r) : 0 < price r := by
  unfold price
  have := beta_pos hr
  positivity

theorem L_eq (r : ℕ) : L r = 1024 * (BCH.ell r:ℝ)^2 * Real.log 2 := by
  rw [L,risk,one_div_one_div,Real.log_pow]
  simp [β]

theorem price_eq (hr : 1 ≤ r) : price r * L r = Real.log 2 := by
  rw [price,L,risk,one_div_one_div,Real.log_pow]
  have := beta_pos hr
  field_simp

theorem matched (hr : 1 ≤ r) {γ : ℝ} (hγ : 0 < γ) :
    γ/2 ≤ γ * price r * L r ∧ γ * price r * L r ≤ 2*γ := by
  rw [mul_assoc,price_eq hr]
  constructor <;> nlinarith [two_thirds_lt_log_two,Real.log_two_lt_d9]

theorem log_le_ell (r : ℕ) : Real.log ((r:ℝ)+1) ≤ BCH.ell r * Real.log 2 := by
  rw [BCH.ell_eq,← div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  exact Nat.le_ceil (Real.logb 2 ((r:ℝ)+1))

theorem L_log (hr : 1 ≤ r) : Real.log ((r:ℝ)+1) ≤ L r := by
  have ha : (1:ℝ) ≤ BCH.ell r := by exact_mod_cast BCH.ell_pos hr
  rw [L_eq]
  apply (log_le_ell r).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.log_nonneg (by norm_num))

theorem L_pos (hr : 1 ≤ r) : 0 < L r :=
  (Real.log_pos (lt_add_of_pos_left _ (Nat.cast_pos.mpr hr))).trans_le (L_log hr)

theorem L_scale (hr : 1 ≤ r) :
    1024 * Real.logb 2 ((r:ℝ)+1)^2 * Real.log 2 ≤ L r ∧
    L r ≤ 4096 * Real.logb 2 ((r:ℝ)+1)^2 * Real.log 2 := by
  have h1 := one_le_logb_two_succ hr
  have h2 : Real.logb 2 ((r:ℝ)+1) ≤ BCH.ell r := by rw [BCH.ell_eq]; exact Nat.le_ceil _
  have h3 := ceil_logb_two_le_double hr
  rw [← BCH.ell_eq] at h3
  rw [L_eq]
  constructor <;> apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  · nlinarith
  · nlinarith [Nat.cast_nonneg (α := ℝ) (BCH.ell r)]

theorem unit_one (hr : 1 ≤ r) : 1 ≤ unitCost r := by
  have ha := BCH.ell_pos hr
  rw [unitCost,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show BCH.ell r ≤ r from
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self)

theorem unit_compare (hr : 1 ≤ r) : unitCost r ≤ scale r ∧ scale r ≤ 2*unitCost r := by
  have h1 := one_le_logb_two_succ hr
  have h2 : Real.logb 2 ((r:ℝ)+1) ≤ BCH.ell r := by rw [BCH.ell_eq]; exact Nat.le_ceil _
  have h3 := ceil_logb_two_le_double hr
  rw [← BCH.ell_eq] at h3
  have hl : 0 < Real.logb 2 ((r:ℝ)+1) := by linarith
  have ha := BCH.ell_pos hr
  unfold unitCost scale
  constructor
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl h2
  · rw [← mul_div_assoc,div_le_div_iff₀ hl (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) r)]

theorem proposal_bound {φ : ℝ} (hφ : 0 ≤ φ)
    (h : (r:ℝ) ≤ 40 * BCH.ell r * φ) :
    (r:ℝ)*Real.log ((r:ℝ)+1) ≤ 16 * L r * φ := by
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hn : 0 ≤ (BCH.ell r:ℝ) * Real.log 2 := by positivity
  calc
    _ ≤ (r:ℝ)*(BCH.ell r * Real.log 2) := mul_le_mul_of_nonneg_left (log_le_ell _) (by positivity)
    _ ≤ (40 * BCH.ell r * φ)*(BCH.ell r * Real.log 2) := mul_le_mul_of_nonneg_right h hn
    _ ≤ _ := by
      rw [L_eq]
      linarith only [show 0 ≤ (BCH.ell r:ℝ)^2 * Real.log 2 * φ by positivity]

end
end PaperMath.Graph
