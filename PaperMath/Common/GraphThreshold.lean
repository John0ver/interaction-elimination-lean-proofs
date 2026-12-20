module

public import PaperMath.Common.GraphLogs
public import PaperMath.Common.CompleteNonlinear

/-! Unnumbered argument after L.8, also used in N.8. The threshold for absorbing acquisition into the geometric graph scale is compared with natural logarithms on both sides. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open JIsolation
variable {ℓ c : ℝ}

def geoThreshold (r : ℕ) := (BCH.ell r:ℝ)*Real.log ((BCH.ell r:ℝ)+1)

theorem threshold_suffices (hr : 1 ≤ r) (hl : geoThreshold r ≤ ℓ) :
    acquisition r ℓ ≤ 2*unitCost r := by
  have ha : (0:ℝ) < BCH.ell r := Nat.cast_pos.mpr (BCH.ell_pos hr)
  have hs := Real.log_pos (show 1 < (BCH.ell r:ℝ)+1 by linarith)
  have ht : 0 < geoThreshold r := mul_pos ha hs
  have hu : geoThreshold r + 1 ≤ ((BCH.ell r:ℝ)+1)^2 := by
    have hy := Real.log_le_sub_one_of_pos (show 0 < (BCH.ell r:ℝ)+1 by positivity)
    unfold geoThreshold
    nlinarith
  apply (Complete.acquisition_anti r ht hl).trans
  have hm := Real.log_le_log (show 0 < geoThreshold r + 1 by positivity) hu
  rw [Real.log_pow,Nat.cast_ofNat] at hm
  rw [acquisition,unitCost,div_le_iff₀ ht]
  apply (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) r)).trans_eq
  unfold geoThreshold
  field_simp

theorem threshold_required (hr : 1 ≤ r) (hl : 0 < ℓ)
    (ha : c < Real.log ((BCH.ell r:ℝ)+1)) (hu : acquisition r ℓ ≤ c*unitCost r) :
    (BCH.ell r:ℝ) ≤ ℓ ∧ geoThreshold r ≤ c*ℓ := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have he : 0 < (BCH.ell r:ℝ) := Nat.cast_pos.mpr (BCH.ell_pos hr)
  have h' : (BCH.ell r:ℝ) ≤ ℓ := by
    by_contra! hh
    have hb := (Complete.acquisition_anti r hl hh.le).trans hu
    rw [acquisition,unitCost,← mul_div_assoc,div_le_div_iff_of_pos_right he] at hb
    exact (not_lt_of_ge hb) (by linarith only [mul_lt_mul_of_pos_left ha hr0])
  refine ⟨h',?_⟩
  rw [acquisition,unitCost,← mul_div_assoc,div_le_div_iff₀ hl he] at hu
  have hlog := Real.log_le_log (show 0 < (BCH.ell r:ℝ)+1 by positivity)
    (add_le_add_left h' 1)
  apply le_of_mul_le_mul_left _ hr0
  unfold geoThreshold
  linarith only [hu,mul_le_mul_of_nonneg_left hlog (mul_pos hr0 he).le]

theorem ell_natural (hr : 16 ≤ r) :
    Real.log r ≤ (BCH.ell r:ℝ) ∧ (BCH.ell r:ℝ) ≤ 6*Real.log r := by
  have hL := (Acquisition.logs hr).1
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨hl,hu⟩ := binary_window (by omega : 2 ≤ r)
  have h0 : 0 ≤ Real.log r := by linarith
  rw [Real.logb] at hl hu
  constructor
  · apply le_trans _ hl
    rw [le_div_iff₀ h2]
    exact mul_le_of_le_one_right h0 (by linarith [Real.log_two_lt_d9])
  · apply hu.trans
    rw [← mul_div_assoc,div_le_iff₀ h2]
    linarith only [mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le h0]

theorem threshold_scale (hr : 16 ≤ r) :
    Real.log r * Real.log (Real.log r) ≤ geoThreshold r ∧
    geoThreshold r ≤ 24 * (Real.log r * Real.log (Real.log r)) := by
  have hL : 2 ≤ Real.log r := by linarith [(Acquisition.logs hr).1]
  have hL0 : 0 < Real.log r := by linarith
  have hh := Real.log_nonneg (by linarith : 1 ≤ Real.log r)
  obtain ⟨hl,hu⟩ := ell_natural hr
  have h1 := Real.log_le_log hL0 (show Real.log r ≤ (BCH.ell r:ℝ)+1 by linarith)
  have h2 : (BCH.ell r:ℝ)+1 ≤ (Real.log r)^4 := by
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 3
    nlinarith only [hu,hL,mul_le_mul_of_nonneg_left h3 hL0.le]
  have h4 := Real.log_le_log (by positivity : 0 < (BCH.ell r:ℝ)+1) h2
  rw [Real.log_pow,Nat.cast_ofNat] at h4
  exact ⟨mul_le_mul hl h1 hh (by positivity),
    (mul_le_mul hu h4 (hh.trans h1) (by positivity)).trans_eq (by ring)⟩

end
end PaperMath.Graph
