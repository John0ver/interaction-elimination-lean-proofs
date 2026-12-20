module

public import PaperMath.Appendix.AExplicitConstants

/-! Appendix J.5, physical page 72. Stronger isolation and the acquisition
term at the complete-block geometric threshold, (J.30)–(J.32). -/
@[expose] public section
namespace PaperMath.JIsolation
noncomputable section
open scoped Classical

/-- AM–GM in the form needed for s = b + 2 in (J.30). -/
theorem isolation_scalar {R s : ℝ} (hr : 0 ≤ R) (hs : 0 < s) :
    Real.sqrt (2*R) - 2 ≤ s - 2 + R / (2*s) := by
  have hsq := Real.sq_sqrt (show 0 ≤ 2*R by positivity)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*s)]
  nlinarith [sq_nonneg (2*s - Real.sqrt (2*R))]

theorem appendix_J30 {ι : Type*} [Fintype ι] {C : Set (ι → ZMod 2)}
    (hC : C.Nonempty) (hr : 16 ≤ Fintype.card ι) :
    Real.sqrt (2*(Fintype.card ι : ℝ)) - 2 ≤ cellObjective C := by
  have hr' : (16 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hb := cellDeficit_nonneg hC
  unfold cellObjective
  by_cases h : cellDeficit C ≤ (Fintype.card ι : ℝ) - 1
  · have ha := isolation_scalar (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
      (show 0 < cellDeficit C + 2 by positivity)
    linarith [meanCertificate_isolation_lower hC (by omega) h]
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Fintype.card ι by positivity)
    have hd : Real.sqrt (2 * (Fintype.card ι : ℝ)) ≤ (Fintype.card ι : ℝ) + 1 := by
      nlinarith [sq_nonneg (Fintype.card ι : ℝ)]
    linarith [meanCertificate_nonneg C]

/-- A supporting line for log at 4, applied to sqrt(R+1), gives the
logarithmic comparison throughout R ≥ 16 without a derivative argument. -/
theorem log_le_sqrt_sub_two {R : ℝ} (hR : 16 ≤ R) :
    Real.log (R+1) ≤ Real.sqrt (2*R) - 2 := by
  have hpos : 0 < R+1 := by linarith
  have hs := Real.sqrt_pos.mpr hpos
  have hlog := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (R+1) / 4 by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hpos.le,
    show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at hlog
  push_cast at hlog
  have hrt : 28/5 ≤ Real.sqrt (2*R) := by
    have hh := Real.sq_sqrt (show 0 ≤ 2*R by linarith)
    nlinarith [Real.sqrt_nonneg (2*R)]
  have hcmp := Real.sqrt_le_sqrt (show R+1 ≤ 2*R by linarith)
  linarith [Real.log_two_lt_d9]

abbrev fullF (R : ℕ) := geometricF (⊤ : Submodule (ZMod 2) (Fin R → ZMod 2))

theorem appendix_J31 (R : ℕ) (hR : 16 ≤ R) :
    Real.log ((R : ℝ)+1) ≤ Real.sqrt (2*(R : ℝ))-2 ∧
    Real.sqrt (2*(R : ℝ))-2 ≤ fullF R := by
  refine ⟨log_le_sqrt_sub_two (by exact_mod_cast hR), ?_⟩
  simpa only [fullF, geometricF, Fintype.card_fin] using
    appendix_J30 (optimalCell_spec (⊤ : Submodule (ZMod 2) (Fin R → ZMod 2))).1.1
      (by simpa only [Fintype.card_fin] using hR)

theorem sqrt_le_fullF_add_one (R : ℕ) (hR : 16 ≤ R) :
    Real.sqrt ((R : ℝ)+1) ≤ fullF R + 1 := by
  have hr : (16 : ℝ) ≤ R := by exact_mod_cast hR
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * R by positivity)
  have ht := Real.sq_sqrt (show (0 : ℝ) ≤ R + 1 by positivity)
  have hsmall : 2 * Real.sqrt ((R : ℝ)+1) + 2 ≤ R := by
    nlinarith [mul_nonneg (show 0 ≤ (R : ℝ)-16 by linarith) (Nat.cast_nonneg R : (0 : ℝ) ≤ _)]
  have hcmp : Real.sqrt ((R : ℝ)+1) + 1 ≤ Real.sqrt (2*(R : ℝ)) := by
    nlinarith [Real.sqrt_nonneg ((R : ℝ)+1), Real.sqrt_nonneg (2*(R : ℝ))]
  linarith [(appendix_J31 R hR).2]

theorem fullF_sq_le (R : ℕ) (hR : 16 ≤ R) :
    fullF R ^ 2 ≤ 24 * (R : ℝ) * Real.log ((R : ℝ)+1) := by
  have hr : (16 : ℝ) ≤ R := by exact_mod_cast hR
  have hn : 0 ≤ Real.log ((R : ℝ)+1) := Real.log_nonneg (by linarith)
  have hlog : 0 ≤ Real.logb 2 ((R : ℝ)+1) := by
    rw [Real.logb]
    exact div_nonneg hn (by linarith [two_thirds_lt_log_two])
  have hp : 0 ≤ fullF R := by
    have h := appendix_J31 R hR
    linarith [h.1, h.2]
  have hf : fullF R ≤ 3 * Real.sqrt ((R : ℝ) * Real.logb 2 ((R : ℝ)+1)) :=
    geometricF_complete_upper R
  have hsq := pow_le_pow_left₀ hp hf 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog)] at hsq
  have hratio : Real.logb 2 ((R : ℝ)+1) ≤ 3/2 * Real.log ((R : ℝ)+1) := by
    rw [Real.logb, div_le_iff₀ (by linarith [two_thirds_lt_log_two] : 0 < Real.log 2)]
    nlinarith [mul_le_mul_of_nonneg_right two_thirds_lt_log_two.le hn]
  nlinarith [mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg R : (0 : ℝ) ≤ _),
    mul_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ _) hn]

/-- The paper's A_L, specialized below at L = F_R. -/
def acquisition (R : ℕ) (L : ℝ) : ℝ := R * Real.log (L+1) / L

theorem appendix_J32 (R : ℕ) (hR : 16 ≤ R) :
    fullF R / 48 ≤ acquisition R (fullF R) := by
  have hr : (16 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 := appendix_J31 R hR
  have hpos : 0 < fullF R :=
    (Real.log_pos (by linarith : (1 : ℝ) < R + 1)).trans_le (h1.1.trans h1.2)
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < R+1))
    (sqrt_le_fullF_add_one R hR)
  rw [Real.log_sqrt (by positivity)] at hlog
  unfold acquisition
  apply (le_div_iff₀ hpos).mpr
  nlinarith [fullF_sq_le R hR, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg R : (0 : ℝ) ≤ _)]

end
end PaperMath.JIsolation
