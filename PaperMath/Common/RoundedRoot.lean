module

public import PaperMath.Common.RationalLesson
public import PaperMath.Common.CubeGeometry

/-! F.7. Sharp per-root bounds for the rational minimizer, including the zero-deficit case. -/
@[expose] public section
namespace PaperMath.RationalVertex
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

theorem score_formula (C : Set (ι → ZMod 2)) :
    (score C : ℝ) =
      ((Fintype.card ι : ℝ) - Nat.log 2 C.toFinset.card) + meanCertificate C := by
  unfold score meanCertificate
  push_cast
  simp only [value_eq]

/-- A proper nonempty cell has integer deficit at least one. This unit
absorbs the rounding loss in the mean certificate. -/
theorem proper_score {C : Set (ι → ZMod 2)} (hc : C.Nonempty) (hp : C ≠ Set.univ) :
    1 + meanCertificate C ≤ (score C : ℝ) := by
  have hn := (Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hc)).ne'
  have hlt : C.toFinset.card < 2 ^ Fintype.card ι := by
    have h := (Finset.card_lt_iff_ne_univ _).mpr (mt Set.toFinset_eq_univ.mp hp)
    simpa only [Fintype.card_fun,ZMod.card] using h
  have hl : Nat.log 2 C.toFinset.card + 1 ≤ Fintype.card ι :=
    Nat.log_lt_of_lt_pow hn hlt
  rw [score_formula]
  have h : (Nat.log 2 C.toFinset.card : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hl
  linarith

/-- The rounded choice retains the very same per-root budget as D.2.
For the entire cube, the dimension bound already controls every root. -/
theorem rounded_root {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (hr : 1 ≤ Fintype.card ι) {C : Set (ι → ZMod 2)}
    (hc : AdmissibleCell W C) (hm : ∀ D, AdmissibleCell W D → score C ≤ score D)
    (z : ι → ZMod 2) (E : Set (ι → ZMod 2)) (he : tau z E ≤ 2 * meanCertificate C) :
    tau z E ≤ 2 * geometricF W := by
  have hcmp : (score C:ℝ) ≤ score (optimalCell W) := by
    exact_mod_cast hm _ (optimalCell_spec W).1
  have hs : (score C:ℝ) < geometricF W + 1 :=
    hcmp.trans_lt (score_bounds (optimalCell W)).2
  by_cases h : C = Set.univ
  · have ha : meanCertificate C ≤ (score C:ℝ) := by
      apply le_trans _ (score_bounds C).1
      unfold cellObjective
      exact le_add_of_nonneg_left (cellDeficit_nonneg hc.1)
    rw [h,meanCertificate_univ] at ha
    rw [h] at hs
    exact (tau_le_card z E).trans (by linarith [one_le_geometricF W hr])
  · linarith [proper_score hc.1 h]

end
end PaperMath.RationalVertex
