module

public import PaperMath.Common.LowRadius

/-! L.26–L.28. The exact dyadic constants for the odd coordinate vote and the error radius. The logarithmic estimate also covers the regime in which the radius is one. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open BoundedBlock Correction
variable {δ : ℝ}

def invRate (δ : ℝ) := (2:ℝ)^128 * ((precision δ:ℝ)+1)
def qbar (δ : ℝ) := 1/invRate δ
def samples (δ : ℝ) := repetitions (invRate δ)
def radius (r : ℕ) (δ : ℝ) := ⌈8*r*qbar δ⌉₊

theorem invRate_pos (δ : ℝ) : 0 < invRate δ := by unfold invRate; positivity
theorem qbar_pos (δ : ℝ) : 0 < qbar δ := one_div_pos.mpr (invRate_pos _)
theorem samples_pos (δ : ℝ) : 0 < samples δ := repetitions_pos _
theorem samples_odd (δ : ℝ) : Odd (samples δ) := repetitions_odd _

theorem invRate_lower (δ : ℝ) : (2:ℝ)^128 ≤ invRate δ :=
  le_mul_of_one_le_right (by positivity) (by simp)

theorem invRate_two (δ : ℝ) : 2 ≤ invRate δ :=
  le_trans (by norm_num : (2:ℝ) ≤ 2^128) (invRate_lower _)

theorem qbar_small (δ : ℝ) : qbar δ ≤ 1/(2:ℝ)^128 :=
  one_div_le_one_div_of_le (by positivity) (invRate_lower _)

theorem samples_error (δ : ℝ) : Real.exp (-(samples δ:ℝ)/32) ≤ qbar δ :=
  repetitions_error (one_le_two.trans (invRate_two δ))

theorem samples_bound (hd : 0 < δ) (he : δ ≤ 1/8) :
    (samples δ:ℝ) ≤ 13000 * Real.log (Real.log (1/δ)+1) := by
  obtain ⟨_,_,hq⟩ := precision_spec hd he
  have hl := Acquisition.log_eight hd he
  have h : (precision δ:ℝ)+1 ≤ (Real.log (1/δ)+1)^2 := by nlinarith
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Nat.cast_ofNat] at h1
  apply (repetitions_le (invRate_two δ)).trans
  rw [invRate,Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
  linarith only [log_succ_one hl,h1,Real.log_two_lt_d9]

theorem radius_pos (hr : 1 ≤ r) (δ : ℝ) : 1 ≤ radius r δ := by
  have hq := qbar_pos δ
  exact Nat.ceil_pos.mpr (by positivity : 0 < 8*(r:ℝ)*qbar δ)

theorem radius_le (hr : 4 ≤ r) (δ : ℝ) : 2 * radius r δ ≤ r := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hq := qbar_pos δ
  have hu : 8*qbar δ ≤ 1/4 := by linarith [qbar_small δ]
  have ha := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*(r:ℝ)*qbar δ)
  change (radius r δ:ℝ) < _ at ha
  exact_mod_cast (show 2*(radius r δ:ℝ) ≤ r by
    linarith only [ha,hr',mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) r)])

theorem radius_rate (r : ℕ) (δ : ℝ) : 8*(r:ℝ)*qbar δ ≤ radius r δ := Nat.le_ceil _

theorem radius_continuous (hd : 0 < δ) (he : δ ≤ 1/8) (r : ℕ) :
    8*(r:ℝ)*qbar δ ≤ (r:ℝ)/(Real.log (1/δ)+1) := by
  have hl := Acquisition.log_eight hd he
  have hq := (precision_spec hd he).2.1
  have hh : 8*(Real.log (1/δ)+1) ≤ invRate δ := by
    unfold invRate
    linarith
  rw [qbar,mul_one_div,div_le_div_iff₀ (invRate_pos _) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) r)]

theorem radius_one (hd : 0 < δ) (he : δ ≤ 1/8) (hr : 1 ≤ r)
    (h : (r:ℝ)-1 ≤ Real.log (1/δ)) : radius r δ = 1 := by
  apply le_antisymm _ (radius_pos hr δ)
  rw [radius,Nat.ceil_le,Nat.cast_one]
  apply (radius_continuous hd he r).trans
  rw [div_le_one (by linarith [Acquisition.log_eight hd he])]
  linarith

end
end PaperMath.Graph
