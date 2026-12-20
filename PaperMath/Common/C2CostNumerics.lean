module

public import PaperMath.Common.C2Thresholds

/-! The final scalar risk and expected-fee estimates for the actual C.2 sample
counts, heights, and finite retry budget. No final risk or fee bound is assumed. -/

@[expose] public section
namespace PaperMath
namespace C2
noncomputable section

theorem risk_numeric_bound {R m : ℕ} {delta : ℝ}
    (hR : 16 ≤ R) (hm : 1 ≤ m) (hd : 0 < delta)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) :
    let sigma := delta / (m : ℝ)
    let J := attemptCount R
    let H := verificationHeight J sigma
    (J : ℝ) * Real.exp (-(H : ℝ)) + sigma / 4 ≤ sigma / 2 ∧ sigma / 2 ≤ sigma := by
  dsimp only
  obtain ⟨hs, hs1, _⟩ := confidence_parameters hR hm hd hL
  have hJ := (attemptCount_bounds hR).1
  have hJpos : (0 : ℝ) < attemptCount R := by exact_mod_cast (by omega : 0 < attemptCount R)
  have he := verificationHeight_error (attemptCount R) hJ hs hs1
  have hmule := mul_le_mul_of_nonneg_left he hJpos.le
  have hc : (attemptCount R : ℝ) * ((delta / (m : ℝ)) / (4 * (attemptCount R : ℝ))) =
      (delta / (m : ℝ)) / 4 := by field_simp
  rw [hc] at hmule
  constructor <;> linarith

/-- The explicit universal constant 2^34 bounds the actual retry/fallback fee. -/
theorem fee_numeric_bound {R m r : ℕ} {delta t0 : ℝ}
    (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R) (hr : 1 ≤ r) (hrR : r ≤ R)
    (hd : 0 < delta) (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) (ht0 : 1 ≤ t0) :
    let L := Real.log (1 / delta)
    let sigma := delta / (m : ℝ)
    let J := attemptCount R
    let H := verificationHeight J sigma
    let np := majoritySamples ((r : ℝ) + 1)
    let nf := majoritySamples (4 * (r : ℝ) / sigma)
    (5 / 4 : ℝ) * ((r : ℝ) * (np : ℝ) + (3 * (2 : ℝ) ^ 28) * t0 * (H : ℝ)) +
        (1 / 5 : ℝ) ^ J * ((r : ℝ) * (nf : ℝ)) ≤
      (2 : ℝ) ^ 34 * (t0 * L + (r : ℝ) * Real.log ((r : ℝ) + 1) + (r : ℝ) * L / (R : ℝ) ^ 3) := by
  dsimp only
  obtain ⟨hs, hs1, hLgt⟩ := confidence_parameters hR hm hd hL
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hL0 : 0 ≤ Real.log (1 / delta) := by linarith
  have ht00 : 0 ≤ t0 := by linarith
  have hp := majoritySamples_le_log (by linarith : (2 : ℝ) ≤ (r : ℝ) + 1)
  have ha : (2 : ℝ) ≤ 4 * (r : ℝ) / (delta / (m : ℝ)) :=
    (le_div_iff₀ hs).mpr (by linarith)
  have hf := majoritySamples_le_log ha
  obtain ⟨hlf, hlf'⟩ := fallback_log_le_four_L hR hm hmR hr hrR hd hL
  have hnf : (majoritySamples (4 * (r : ℝ) / (delta / (m : ℝ))) : ℝ) ≤
      4096 * Real.log (1 / delta) := by linarith
  obtain ⟨hH, hH'⟩ := verificationHeight_le_seven_L hR hm hmR hd hL
  have hheight : (verificationHeight (attemptCount R) (delta / (m : ℝ)) : ℝ) ≤
      7 * Real.log (1 / delta) := hH.trans hH'
  have hproposal := mul_le_mul_of_nonneg_left hp hr0
  have hverify := mul_le_mul_of_nonneg_left hheight
    (by positivity : 0 ≤ (3 * (2 : ℝ) ^ 28) * t0)
  have hA : (r : ℝ) * (majoritySamples ((r : ℝ) + 1) : ℝ) +
      (3 * (2 : ℝ) ^ 28) * t0 * (verificationHeight (attemptCount R) (delta / (m : ℝ)) : ℝ) ≤
      1024 * ((r : ℝ) * Real.log ((r : ℝ) + 1)) + 21 * (2 : ℝ) ^ 28 * (t0 * Real.log (1 / delta)) := by
    nlinarith
  have hF := mul_le_mul_of_nonneg_left hnf hr0
  have hgeom := attemptCount_geometric_bound hR
  have hF0 : 0 ≤ (r : ℝ) * (majoritySamples (4 * (r : ℝ) / (delta / (m : ℝ))) : ℝ) := by positivity
  have htail := mul_le_mul hgeom hF hF0 (by positivity : 0 ≤ 1 / (R : ℝ) ^ 3)
  have hmain := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 5 / 4)
  have hlog0 : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : 0 ≤ (r : ℝ) * Real.log ((r : ℝ) + 1) := mul_nonneg hr0 hlog0
  have hQ : 0 ≤ t0 * Real.log (1 / delta) := mul_nonneg ht00 hL0
  have hD : 0 ≤ (r : ℝ) * Real.log (1 / delta) / (R : ℝ) ^ 3 := by positivity
  have htail_eq : (1 / (R : ℝ) ^ 3) * ((r : ℝ) * (4096 * Real.log (1 / delta))) =
      4096 * ((r : ℝ) * Real.log (1 / delta) / (R : ℝ) ^ 3) := by ring
  rw [htail_eq] at htail
  nlinarith

end
end C2
end PaperMath
