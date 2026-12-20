module

public import PaperMath.Common.GraphTuning
public import PaperMath.Common.CorrectionLesson

/-! L.34–L.36. The actual fallback and each verification are charged only with their reach probabilities. The label fee will be added once. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Correction
variable {g : ℕ} {δ L : ℝ}

def graphCharge (r g : ℕ) (L : ℝ) :=
  (2^33:ℝ) * (r * Real.log (L+1) + (r:ℝ)*L/g + (L+Real.log r)/(r:ℝ)^2)

theorem graphCharge_nonneg (hr : 16 ≤ r) (g : ℕ) (hL : 2 ≤ L) : 0 ≤ graphCharge r g L := by
  have h1 : 0 ≤ L := by linarith
  have h2 : 0 ≤ Real.log (L+1) := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ Real.log r := zero_le_one.trans (large_log hr hL).1
  unfold graphCharge
  positivity

theorem height_eq (hd : 0 < δ) (he : δ ≤ 1/8) :
    height δ = precision δ + 4 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hq : 0 ≤ Real.logb 2 (1/δ) :=
    div_nonneg (by linarith [Acquisition.log_eight hd he]) h2.le
  have hi : Real.logb 2 (8/δ) = Real.logb 2 (1/δ) + ((3:ℕ):ℝ) := by
    rw [Real.logb,Real.logb,Real.log_div (by norm_num) hd.ne',
      Real.log_div one_ne_zero hd.ne',Real.log_one,show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    field_simp
    ring
  rw [height,precision,hi,Nat.ceil_add_natCast hq]

theorem graph_charge_bound (hr : 16 ≤ r) (hg : 1 ≤ g) (hd : 0 < δ) (he : δ ≤ 1/8) :
    3/2 * (r * (samples δ:ℝ) + (3 * 2^28:ℝ) * (r / (g:ℝ)) * height δ) +
      (1/3:ℝ)^retries r * (r * (fallback r δ:ℝ)) ≤ graphCharge r g (Real.log (1/δ)) := by
  let L := Real.log (1/δ)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hg' : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hL : 2 ≤ L := Acquisition.log_eight hd he
  have hL' : 0 ≤ L := by linarith
  have ha : (r:ℝ) * samples δ ≤ 13000 * (r * Real.log (L+1)) := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_left (samples_bound hd he) hr'.le]
  have hb : (r:ℝ)/g * height δ ≤ 4 * (r * L/g) := by
    have hh : (height δ:ℝ) ≤ 4*L := (appendix_J6 hd he).2.1
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (r:ℝ)/g)).trans_eq
    ring
  have hc : (1/3:ℝ)^retries r * (r * (fallback r δ:ℝ)) ≤
      200 * ((L + Real.log r)/(r:ℝ)^2) := by
    have hf : (fallback r δ:ℝ) ≤ 200*(L+Real.log r) := (fallback_bound hr hd he).2.2.2
    apply (mul_le_mul (retries_spec hr).2.2.2.2
      (mul_le_mul_of_nonneg_left hf hr'.le) (by positivity) (by positivity)).trans_eq
    field_simp
  have hl : 0 ≤ Real.log (L+1) := Real.log_nonneg (by linarith)
  have hlr : 0 ≤ Real.log r := zero_le_one.trans (large_log hr hL).1
  have h1 : 0 ≤ (r:ℝ)*Real.log (L+1) := by positivity
  have h2 : 0 ≤ (r:ℝ)*L/g := by positivity
  have h3 : 0 ≤ (L + Real.log r)/(r:ℝ)^2 := by positivity
  change 3/2 * (r * (samples δ:ℝ) + (3 * 2^28:ℝ) * (r/(g:ℝ)) * height δ) + _ ≤ graphCharge r g L
  unfold graphCharge
  linarith only [ha,hb,hc,h1,h2,h3]

end
end PaperMath.Graph
