module

public import PaperMath.Common.AcquisitionRatio

/-! The rational counterfamily immediately after H.9. In particular
the inverse-polynomial whole-chain risk gives a divergent normalized
lower bound, uniformly for every possible admissible policy. -/
@[expose] public section
namespace PaperMath.Acquisition.Dyadic
noncomputable section
open Filter Topology
variable {R : ℕ}

def a (R : ℕ) := Nat.ceil (Real.logb 2 R)
def δ (R : ℕ) : ℝ := 1/2^a R
def w (R : ℕ) : ℝ := 1/a R
def L (R : ℕ) := Real.log (1/δ R)

theorem rational (R : ℕ) :
    δ R = ((1/2^a R:ℚ) : ℝ) ∧ w R = ((1/a R:ℚ) : ℝ) ∧
    L R = a R * Real.log 2 := by
  simp [δ,w,L,Real.log_pow]

theorem prices (hr : 16 ≤ R) :
    0 < δ R ∧ δ R ≤ 1/8 ∧ 0 < w R ∧ w R * L R = Real.log 2 ∧
    2 ≤ Real.log R ∧ Real.log R ≤ L R ∧ L R ≤ 2 * Real.log R := by
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2^4)
    (show (2:ℝ)^4 ≤ R by linarith)
  rw [Real.log_pow] at hl
  push_cast at hl
  have hn : 2 ≤ Real.log R := by linarith [two_thirds_lt_log_two]
  have hp : 0 < Real.logb 2 R := div_pos (by linarith) h2
  have ha : Real.logb 2 R ≤ (a R:ℝ) := Nat.le_ceil _
  have ha' := Nat.ceil_lt_add_one hp.le
  have ha0 := hp.trans_le ha
  have hδ : 0 < δ R := by unfold δ; positivity
  have he : (R:ℝ) ≤ 2 ^ a R := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp ha
  have hδ' : δ R ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨hδ,hδ',by unfold w; positivity,?_,hn,?_⟩
  · rw [w,(rational R).2.2]; field_simp
  · rw [(rational R).2.2]
    change (a R:ℝ) < Real.log R / Real.log 2 + 1 at ha'
    exact ⟨(div_le_iff₀ h2).mp ha,
      by linarith only [(lt_div_iff₀ h2).mp (show (a R:ℝ)-1 < Real.log R / Real.log 2
        by linarith),hn,Real.log_two_lt_d9]⟩

theorem shape (hr : 16 ≤ R) :
    L R / BCH.separation R ≤
      4 * (Real.log R * Real.sqrt (Real.log R) / Real.sqrt R) := by
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  obtain ⟨_,_,_,_,h2,hL,hu⟩ := prices hr
  have hs := Real.log_le_log (by positivity : 0 < (R:ℝ)+1)
    (show (R:ℝ)+1 ≤ (R:ℝ)^2 by nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at hs
  have hb : Real.logb 2 ((R:ℝ)+1) ≤ 4 * Real.log R := by
    rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
    linarith only [hs,h2,mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
      (show 0 ≤ Real.log R by linarith)]
  have hs' := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num] at hs'
  rw [BCH.separation,Real.sqrt_div (Nat.cast_nonneg _),div_div_eq_mul_div,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have ht := mul_le_mul hu hs' (Real.sqrt_nonneg _) (show 0 ≤ 2 * Real.log R by linarith)
  linarith only [ht]

theorem limit : Tendsto (fun R : ℕ => Real.log (R:ℝ) * Real.sqrt (Real.log R) / Real.sqrt R)
    atTop (𝓝 0) := by
  have h := (((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).pow 3).sqrt
  simp only [Function.comp_def,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with R hr
  have hl := Real.log_nonneg (show (1:ℝ) ≤ R by exact_mod_cast hr)
  rw [div_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (1:ℝ)/3 * ((3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one,
    Real.sqrt_div (pow_nonneg hl _),pow_succ,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hl]

theorem little : Tendsto (fun R => L R / BCH.separation R) atTop (𝓝 0) := by
  have h := limit.const_mul 4
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 16] with R hr
    obtain ⟨_,_,_,_,h1,h2,_⟩ := prices hr
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 16] with R hr
    exact shape hr

end
end PaperMath.Acquisition.Dyadic
