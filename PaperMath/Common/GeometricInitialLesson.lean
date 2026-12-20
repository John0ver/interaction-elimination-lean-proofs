module

public import PaperMath.Appendix.D1
public import PaperMath.Common.GeometricLowerBound
public import PaperMath.Common.RankSumLogBounds

/-! Applying D.1 to the actual minimizing geometric cell, with explicit
initial-bit and every-root certificate bounds used in D.2. -/
@[expose] public section
namespace PaperMath
noncomputable section
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem optimalCell_component_bounds (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    cellDeficit (optimalCell W) ≤ geometricF W ∧
      meanCertificate (optimalCell W) ≤ geometricF W := by
  have hb := cellDeficit_nonneg (optimalCell_spec W).1.1
  have ht := meanCertificate_nonneg (optimalCell W)
  change _ ≤ cellDeficit (optimalCell W) + meanCertificate (optimalCell W) ∧
    _ ≤ cellDeficit (optimalCell W) + meanCertificate (optimalCell W)
  constructor <;> linarith

theorem logb_dimension_le_geometricF (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : 1 ≤ Fintype.card ι) :
    Real.logb 2 ((Fintype.card ι : ℝ) + 1) ≤ (9 / 2 : ℝ) * geometricF W := by
  have hlog := log_one_add_le_sqrt (show (1 : ℝ) ≤ Fintype.card ι by exact_mod_cast hr)
  have hs := sqrt_third_le_geometricF W hr
  have hF : 0 ≤ geometricF W := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_geometricF W hr)
  rw [Real.logb]
  apply (div_le_iff₀ (by linarith [two_thirds_lt_log_two] : 0 < Real.log 2)).mpr
  have hmul := mul_le_mul_of_nonneg_left (le_of_lt two_thirds_lt_log_two) hF
  nlinarith

theorem geometric_initial_lesson (Q : Matrix κ ι (ZMod 2))
    (hQ : Q.rank = Fintype.card κ) (hr : 1 ≤ Fintype.card ι) :
    ∃ B : ℕ, (B : ℝ) ≤ 10 * geometricF (rowSpace Q) ∧
      ∃ encode : (κ → ZMod 2) → (Fin B → ZMod 2),
      ∃ decode : (Fin B → ZMod 2) → (κ → ZMod 2) → Set (ι → ZMod 2),
        (∀ x d, x ∈ decode (encode (Q.mulVec x + d)) d) ∧
        (∀ label d z, z ∈ decode label d →
          tau z (decode label d) ≤ 2 * geometricF (rowSpace Q)) := by
  obtain ⟨B, hB, enc, dec, hcontains, hcert⟩ := appendix_D1 Q hQ (optimalCell (rowSpace Q))
    (optimalCell_spec _).1.1 (optimalCell_spec _).1.2
  have hc := optimalCell_component_bounds (rowSpace Q)
  have hl := logb_dimension_le_geometricF (rowSpace Q) hr
  have hF := one_le_geometricF (rowSpace Q) hr
  refine ⟨B, by linarith, enc, dec, hcontains, ?_⟩
  intro label d z hz
  exact (hcert label d z hz).trans (by linarith)

end
end PaperMath
