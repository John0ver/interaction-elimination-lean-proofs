module

public import PaperMath.Appendix.G1
public import PaperMath.Common.PowerChecks

/-! Mathematical components of Lemma K.1: compulsory residual certificates,
monotonicity and the explicit certificate after low-weight alternatives are excluded.
The small collection of checks is a separate construction. -/
@[expose] public section
namespace PaperMath
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

theorem orthogonal_antitone {V W : Submodule (ZMod 2) (ι → ZMod 2)} (hVW : V ≤ W) :
    orthogonal W ≤ orthogonal V := by
  intro x hx v hv
  exact hx v (hVW hv)

theorem geometricG_antitone {V W : Submodule (ZMod 2) (ι → ZMod 2)} (hVW : V ≤ W) :
    geometricG W ≤ geometricG V :=
  geometricG_le ((optimalSubspace_spec V).1.trans hVW)

theorem residual_tau_le_geometricG (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    tau 0 (orthogonal W : Set (ι → ZMod 2)) ≤ geometricG W := by
  have h := tau_mono (z := (0 : ι → ZMod 2))
    (orthogonal_antitone (optimalSubspace_spec W).1)
  change tau 0 (orthogonal W : Set (ι → ZMod 2)) ≤
    (Module.finrank (ZMod 2) (optimalSubspace W) : ℝ) +
      tau 0 (orthogonal (optimalSubspace W) : Set (ι → ZMod 2))
  linarith [Nat.cast_nonneg (Module.finrank (ZMod 2) (optimalSubspace W)) (α := ℝ)]

/-- Equation (K.3), with the complete-knowledge value retained explicitly. -/
theorem residual_geometric_lower_max (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    max (tau 0 (orthogonal W : Set (ι → ZMod 2)))
      (geometricG (⊤ : Submodule (ZMod 2) (ι → ZMod 2))) ≤ geometricG W :=
  max_le (residual_tau_le_geometricG W) (geometricG_antitone le_top)

/-- The lower half of (K.1), including dimensions zero and one, with c₀=1/256. -/
theorem residual_geometric_lower (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    (1 / 256 : ℝ) * (tau 0 (orthogonal W : Set (ι → ZMod 2)) +
      Real.sqrt ((Fintype.card ι : ℝ) * Real.logb 2 ((Fintype.card ι : ℝ) + 1))) ≤
      geometricG W := by
  have hM := residual_tau_le_geometricG W
  have hU := geometricG_packing_lower W
  have hM0 := tau_nonneg (0 : ι → ZMod 2) (orthogonal W : Set (ι → ZMod 2))
  nlinarith

def boostedCertificate (a : ι → ℝ) (D : ℕ) : ι → ℝ :=
  capWeights (fun i => a i + 1 / ((D : ℝ) + 1))

/-- The mathematical certificate construction (K.7): kernel alternatives use
the old certificate, and every other surviving word uses its large support. -/
theorem boostedCertificate_feasible {K C : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate 0 K a) (D : ℕ)
    (hlarge : ∀ y ∈ C, y ∉ K → D + 1 ≤ (binarySupport y).card) :
    IsCertificate 0 C (boostedCertificate a D) := by
  apply IsCertificate.cap
  refine ⟨fun i => add_nonneg (ha.1 i) (by positivity), ?_⟩
  intro y hy hy0
  by_cases hyK : y ∈ K
  · exact (ha.2 y hyK hy0).trans (Finset.sum_le_sum (fun i _ => by
      have h : (0 : ℝ) ≤ 1 / ((D : ℝ) + 1) := by positivity
      linarith))
  · have hcard : (D : ℝ) + 1 ≤ ((differingCoordinates (0 : ι → ZMod 2) y).card : ℝ) := by
      have heq : differingCoordinates (0 : ι → ZMod 2) y = binarySupport y := by
        ext i
        simp [differingCoordinates, binarySupport, ne_comm]
      rw [heq]
      exact_mod_cast hlarge y hy hyK
    have hsum : (1 : ℝ) ≤ ∑ i ∈ differingCoordinates (0 : ι → ZMod 2) y,
        (1 / ((D : ℝ) + 1)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact hsum.trans (Finset.sum_le_sum (fun i _ => le_add_of_nonneg_left (ha.1 i)))

theorem boostedCertificate_mass_le {a : ι → ℝ} (D : ℕ) :
    certificateMass (boostedCertificate a D) ≤
      certificateMass a + (Fintype.card ι : ℝ) / ((D : ℝ) + 1) := by
  have h := capWeights_mass_le (fun i => a i + 1 / ((D : ℝ) + 1))
  simpa only [boostedCertificate, certificateMass, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] using h

end
end PaperMath
