module

public import PaperMath.Common.GraphVolume
public import PaperMath.Common.LowCheckBits
public import PaperMath.Common.LowPrice

/-! L.32–L.33. Use the weighted binomial estimate and monotonicity up to the real cutoff. The case of one extra error is separated before bounding the binary ceiling. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open JIsolation
variable {t : ℕ} {δ L₀ : ℝ}

theorem log_volume (ht : 1 ≤ t) (hr : t ≤ r) :
    Real.log (volume r t) ≤ (t:ℝ)*Real.log (Real.exp 1*r/t) := by
  have hv : (0:ℝ) < volume r t := Nat.cast_pos.mpr (volume_pos r t)
  have h := Real.log_le_log hv (volume_bound ht hr)
  rwa [Real.log_pow] at h

theorem entropy_estimate (ht : 1 ≤ t) (hl : 2 ≤ L₀)
    (hs : (t:ℝ) ≤ 2*r/(L₀+1)) :
    (t:ℝ)*Real.log (Real.exp 1*r/t) ≤
      2*r/(L₀+1) * Real.log (Real.exp 1*(L₀+1)/2) ∧
    2*r/(L₀+1) * Real.log (Real.exp 1*(L₀+1)/2) ≤ 4*acquisition r L₀ := by
  have ht0 : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hl0 : 0 < L₀ := by linarith
  have hr0 : (0:ℝ) < r := by
    by_contra! h
    have := div_nonpos_of_nonpos_of_nonneg (by linarith : 2*(r:ℝ) ≤ 0)
      (by positivity : 0 ≤ L₀+1)
    linarith
  have hr : 2*(r:ℝ)/(L₀+1) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h := Correction.entropy_mono ht0 hs hr
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [show Real.exp 1 * r / (2*(r:ℝ)/(L₀+1)) = Real.exp 1*(L₀+1)/2 by field_simp,
    Real.logb,Real.logb,← mul_div_assoc,← mul_div_assoc] at h
  refine ⟨(div_le_div_iff_of_pos_right h2).mp h,?_⟩
  have hb : Real.log (Real.exp 1*(L₀+1)/2) ≤ 2 * Real.log (L₀+1) := by
    rw [Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity),Real.log_exp]
    linarith [Correction.log_succ_one hl]
  have hle : 2*(r:ℝ)/(L₀+1) ≤ 2*(r:ℝ)/L₀ :=
    div_le_div_of_nonneg_left (by positivity) hl0 (by linarith)
  have hlog := Correction.log_succ_one hl
  calc
    _ ≤ 2*(r:ℝ)/(L₀+1) * (2*Real.log (L₀+1)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 2*(r:ℝ)/L₀ * (2*Real.log (L₀+1)) := mul_le_mul_of_nonneg_right hle (by linarith)
    _ = _ := by unfold acquisition; ring

theorem volume_log_bound (hd : 0 < δ) (he : δ ≤ 1/8) (hr : 4 ≤ r)
    (hs : Real.log (1/δ) < (r:ℝ)-1) :
    Real.log (volume r (radius r δ)) ≤ 4*acquisition r (Real.log (1/δ)) := by
  have h := radius_continuous hd he r
  have hl := Acquisition.log_eight hd he
  have hr' : 1 ≤ r := by omega
  have h1 : (1:ℝ) ≤ (r:ℝ)/(Real.log (1/δ)+1) := by
    rw [one_le_div (by linarith)]
    linarith
  have hq := qbar_pos δ
  have hb := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*(r:ℝ)*qbar δ)
  have hk : (radius r δ:ℝ) ≤ 2*(r:ℝ)/(Real.log (1/δ)+1) := by
    rw [mul_div_assoc]
    unfold radius
    linarith
  obtain ⟨ha,hb'⟩ := entropy_estimate (radius_pos hr' δ) hl hk
  exact (log_volume (radius_pos hr' δ) (by have := radius_le hr δ; omega)).trans (ha.trans hb')

theorem extra_log (r t : ℕ) :
    (extra r t:ℝ) ≤ 5 + Real.log (volume r t) / Real.log 2 := by
  have hp : (1:ℝ) ≤ volume r t := by exact_mod_cast volume_pos r t
  have hn : 0 ≤ Real.logb 2 (16*(volume r t:ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  rw [extra_eq]
  apply (Nat.ceil_lt_add_one hn).le.trans
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [Real.logb,Real.log_mul (by norm_num) (by linarith),
    show (16:ℝ) = 2^(4:ℕ) by norm_num,Real.log_pow,Nat.cast_ofNat]
  field_simp
  linarith

theorem extra_bound (hd : 0 < δ) (he : δ ≤ 1/8) (hr : 4 ≤ r) :
    (extra r (radius r δ):ℝ) ≤ 8*(acquisition r (Real.log (1/δ)) + BCH.ell r) := by
  have hr' : 1 ≤ r := by omega
  have hp : (1:ℝ) ≤ BCH.ell r := by exact_mod_cast BCH.ell_pos hr'
  have h0 := (Correction.acq_floor r (Acquisition.log_eight hd he)).1
  by_cases hs : (r:ℝ)-1 ≤ Real.log (1/δ)
  · rw [radius_one hd he hr' hs]
    have hh : (extra r 1:ℝ) ≤ 4+BCH.ell r := by exact_mod_cast extra_one r
    linarith
  · have hv := volume_log_bound hd he hr (lt_of_not_ge hs)
    have hh : Real.log (volume r (radius r δ)) / Real.log 2 ≤
        6*acquisition r (Real.log (1/δ)) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith only [hv,h0,two_thirds_lt_log_two]
    linarith only [hh,extra_log r (radius r δ),hp,h0]

end
end PaperMath.Graph
