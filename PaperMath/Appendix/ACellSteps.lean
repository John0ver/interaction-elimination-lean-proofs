module

public import PaperMath.Appendix.A3
public import PaperMath.Appendix.A4

/-! Equations A.9 and A.12 with the binary deficit and the common information set displayed. -/
@[expose] public section
namespace PaperMath.CellProof
noncomputable section
open scoped Classical


variable {ι : Type*} [Fintype ι]

theorem ratio {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (2:ℝ)^(cellDeficit C - (k:ℝ)) =
      (2:ℝ)^(Fintype.card ι - k) / (C.toFinset.card:ℝ) := by
  have hc : 0 < (C.toFinset.card:ℝ) := by exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
  have he : cellDeficit C - (k:ℝ) =
      ((Fintype.card ι - k:ℕ):ℝ) - Real.logb 2 (C.toFinset.card:ℝ) := by
    unfold cellDeficit
    rw [Nat.cast_sub hk]
    ring
  rw [he,Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,
    Real.rpow_logb (by norm_num) (by norm_num) hc]

/-- Equation A.9 including the positive part for small hidden subsets. -/
theorem appendix_A9 {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) (hkr : k ≤ Fintype.card ι) :
    (Fintype.card ι:ℝ) / k * max (1 - (2:ℝ)^(cellDeficit C - (k:ℝ))) 0 ≤
      meanCertificate C := by
  rw [ratio hC k hkr,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  refine max_le (meanCertificate_ge_counting_fraction hC k hk hkr) ?_
  exact div_nonneg (Finset.sum_nonneg fun x _ => tau_nonneg x C) (Nat.cast_nonneg _)

/-- A.12, choosing the same information coordinates in W for every
teaching space S. Includes a rank-zero target. -/
theorem appendix_A12 (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    let h := Module.finrank (ZMod 2) W
    ∃ (I : Fin h ↪ ι) (e : W ≃ₗ[ZMod 2] (Fin h → ZMod 2)),
      (∀ (w : W) i, e w i = w.val (I i)) ∧
      ∀ S : Submodule (ZMod 2) (Fin h → ZMod 2),
        coordinateLift e S ≤ W ∧
        Module.finrank (ZMod 2) (coordinateLift e S) = Module.finrank (ZMod 2) S ∧
        tau 0 (orthogonal (coordinateLift e S) : Set (ι → ZMod 2)) ≤
          (Fintype.card ι:ℝ) - (h:ℝ) + tau 0 (orthogonal S : Set (Fin h → ZMod 2)) := by
  obtain ⟨I,e,he⟩ := exists_informationCoordinates W
  refine ⟨I,e,he,fun S => ⟨coordinateLift_le e S,coordinateLift_finrank e S,?_⟩⟩
  simpa only [Fintype.card_fin] using coordinateLift_tau_le I e he S

end
end PaperMath.CellProof
