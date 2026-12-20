module

public import PaperMath.Common.CorrectionNumbers

/-! The repeat budget in J.6 and the unconditional risks and
expected observation counts in J.4. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
variable {R t : ℕ} {δ : ℝ}

theorem retries_spec (hr : 16 ≤ R) :
    1 ≤ retries R ∧ R^3 ≤ 3^(retries R) ∧
    (∀ j : ℕ, R^3 ≤ 3^j → retries R ≤ j) ∧
    (retries R:ℝ) ≤ 6*Real.log R ∧ (1/3:ℝ)^retries R ≤ 1/(R:ℝ)^3 := by
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have h3' : 2/3 < Real.log 3 := two_thirds_lt_log_two.trans_le
    (Real.log_le_log (by norm_num) (by norm_num))
  have hl := (Acquisition.logs hr).1
  have ht : 0 < Real.logb 3 ((R:ℝ)^3) := by
    rw [Real.logb,Real.log_pow]; push_cast; positivity
  have h (j : ℕ) : retries R ≤ j ↔ R^3 ≤ 3^j := by
    rw [retries,Nat.ceil_le,Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      Real.rpow_natCast]
    norm_cast
  have hh := (h _).mp (le_refl (retries R))
  refine ⟨Nat.ceil_pos.mpr ht,hh,fun j => (h j).mpr,?_,?_⟩
  · apply (Nat.ceil_lt_add_one ht.le).le.trans
    rw [Real.logb,Real.log_pow,← le_sub_iff_add_le,div_le_iff₀ h3]
    push_cast
    nlinarith
  · rw [one_div,inv_pow,one_div]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hh)

def charge (R t : ℕ) (L : ℝ) :=
  (2^33:ℝ) * (R * Real.log ((R:ℝ)/t) + (R:ℝ) * L / ((2*t+1:ℕ):ℝ) +
    (L + Real.log R)/(R:ℝ)^2)

theorem charge_nonneg (hR : 16 ≤ R) (ht : 1 ≤ t) (hu : 2*t ≤ R)
    {L : ℝ} (hL : 0 ≤ L) : 0 ≤ charge R t L := by
  have hl : 0 ≤ Real.log ((R:ℝ)/t) := Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr ht : (0:ℝ)<t)).mpr
    (by exact_mod_cast (show t ≤ R by omega)))
  have hr := (Acquisition.logs hR).1
  have hr0 : 0 ≤ Real.log R := by linarith
  unfold charge
  positivity

theorem total_error (hR : 16 ≤ R) (hd : 0 < δ) (he : δ ≤ 1/8) :
    3/2 * Real.exp (-(height δ:ℝ)) + R * Real.exp (-(fallback R δ:ℝ)/32) ≤ δ := by
  linarith only [hd,(appendix_J6 hd he).2.2,(fallback_bound hR hd he).2.2.1]

theorem expected_bound (hR : 16 ≤ R) (ht : 1 ≤ t) (hu : 2*t ≤ R)
    (hd : 0 < δ) (he : δ ≤ 1/8) :
    3/2 * (R * (sample R t:ℝ) + (3 * 2^28:ℝ) * (R / ((2*t+1:ℕ):ℝ)) * height δ) +
      (1/3:ℝ)^retries R * (R * (fallback R δ:ℝ)) ≤ charge R t (Real.log (1/δ)) := by
  let L := Real.log (1/δ)
  let d : ℝ := ((2*t+1:ℕ):ℝ)
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : (R:ℝ) * sample R t ≤ 300 * (R * Real.log ((R:ℝ)/t)) := by
    linarith only [mul_le_mul_of_nonneg_left (appendix_J5 ht hu).2.2.2 hR'.le]
  have hb : (R:ℝ)/d * height δ ≤ 4 * (R * L/d) := by
    have hh : (height δ:ℝ) ≤ 4*L := (appendix_J6 hd he).2.1
    apply (mul_le_mul_of_nonneg_left hh (by unfold d; positivity : 0 ≤ (R:ℝ)/d)).trans_eq
    ring
  have hc : (1/3:ℝ)^retries R * (R * (fallback R δ:ℝ)) ≤
      200 * ((L + Real.log R)/(R:ℝ)^2) := by
    have hf : (fallback R δ:ℝ) ≤ 200*(L+Real.log R) := (fallback_bound hR hd he).2.2.2
    apply (mul_le_mul (retries_spec hR).2.2.2.2
      (mul_le_mul_of_nonneg_left hf hR'.le) (by positivity) (by positivity)).trans_eq
    field_simp
  have h1 : 0 ≤ (R:ℝ)*Real.log ((R:ℝ)/t) := by
    linarith only [ha,show (0:ℝ) ≤ R * (sample R t:ℝ) by positivity]
  have h2 : 0 ≤ (R:ℝ)*L/d := by
    have hd' : 0 < d := by unfold d; positivity
    linarith only [hb,show (0:ℝ) ≤ (R:ℝ)/d * height δ by positivity]
  have h3 : 0 ≤ (L + Real.log R)/(R:ℝ)^2 := by
    linarith only [hc,show (0:ℝ) ≤ (1/3:ℝ)^retries R * (R * (fallback R δ:ℝ)) by positivity]
  change 3/2 * (R * (sample R t:ℝ) + (3 * 2^28:ℝ) * (R/d) * height δ) + _ ≤
    (2^33:ℝ) * (R * Real.log ((R:ℝ)/t) + R * L/d + (L + Real.log R)/(R:ℝ)^2)
  linarith only [ha,hb,hc,h1,h2,h3]

end
end PaperMath.Correction
