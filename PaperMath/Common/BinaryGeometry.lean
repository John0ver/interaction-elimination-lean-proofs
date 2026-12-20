module

public import PaperMath.Common.GeometricObjectives

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

theorem log_card_binaryWords :
    Real.log (Fintype.card (ι → ZMod 2) : ℝ) =
      (Fintype.card ι : ℝ) * Real.log 2 := by
  simp [ZMod.card, Nat.cast_pow, Real.log_pow]

theorem logb_card_binaryWords :
    Real.logb 2 (Fintype.card (ι → ZMod 2) : ℝ) = (Fintype.card ι : ℝ) := by
  rw [Real.logb, log_card_binaryWords, mul_div_cancel_right₀]
  exact ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))

theorem cellDeficit_nonneg {C : Set (ι → ZMod 2)} (hC : C.Nonempty) :
    0 ≤ cellDeficit C := by
  classical
  have hcard : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
  have hle : (C.toFinset.card : ℝ) ≤ Fintype.card (ι → ZMod 2) := by
    exact_mod_cast Finset.card_le_univ C.toFinset
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard hle
  rw [logb_card_binaryWords] at hlog
  exact sub_nonneg.mpr hlog

theorem meanCertificate_nonneg (C : Set (ι → ZMod 2)) : 0 ≤ meanCertificate C := by
  classical
  exact div_nonneg (Finset.sum_nonneg fun z _ => tau_nonneg z C) (Nat.cast_nonneg _)

theorem geometricF_nonneg (W : Submodule (ZMod 2) (ι → ZMod 2)) : 0 ≤ geometricF W := by
  exact add_nonneg (cellDeficit_nonneg (optimalCell_spec W).1.1)
    (meanCertificate_nonneg _)

@[simp] theorem cellObjective_singleton (z : ι → ZMod 2) :
    cellObjective ({z} : Set (ι → ZMod 2)) = (Fintype.card ι : ℝ) := by
  classical
  simp [cellObjective, cellDeficit, meanCertificate]

end
end PaperMath
