module

public import PaperMath.Common.ResidualRationalCertificate
public import PaperMath.Common.ResidualParameters
public import PaperMath.Common.CubeGeometry

/-! Lemma K.1, final PDF physical pages 76--77. This includes rational
certificate and independent-row existence, but excludes bit-operation bounds. -/

@[expose] public section
namespace PaperMath
noncomputable section
open scoped Classical

variable {ι : Type*} [Fintype ι]

def residualScale (r : ℕ) : ℝ := Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1))

@[simp] theorem residualScale_zero : residualScale 0 = 0 := by simp [residualScale]

/-- The real certificate in K.7 and its K.8 bound, using the actually selected checks. -/
theorem exists_residual_boosted_certificate (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : 1 ≤ Fintype.card ι) :
    ∃ V : Submodule (ZMod 2) (ι → ZMod 2), ∃ a : ι → ℝ,
      V ≤ W ∧ Module.finrank (ZMod 2) V ≤
        ResidualParameters.cutoff (Fintype.card ι) * ResidualParameters.ell (Fintype.card ι) ∧
      IsCertificate 0 (orthogonal V : Set (ι → ZMod 2)) a ∧ (∀ i, a i ≤ 1) ∧
      ((Module.finrank (ZMod 2) V : ℝ) + certificateMass a ≤
        tau 0 (orthogonal W : Set (ι → ZMod 2)) +
          (ResidualParameters.cutoff (Fintype.card ι) : ℝ) * ResidualParameters.ell (Fintype.card ι) +
          (Fintype.card ι : ℝ) / ((ResidualParameters.cutoff (Fintype.card ι) : ℝ) + 1)) ∧
      (Module.finrank (ZMod 2) V : ℝ) + certificateMass a <
        tau 0 (orthogonal W : Set (ι → ZMod 2)) + 3 * residualScale (Fintype.card ι) := by
  let D := ResidualParameters.cutoff (Fintype.card ι)
  let ell := ResidualParameters.ell (Fintype.card ι)
  have hell : Fintype.card ι + 1 ≤ 2 ^ ell := Nat.le_pow_clog (by norm_num) _
  obtain ⟨V, hVW, hdim, hlarge⟩ := ResidualChecks.exists_small_check_space W D ell hell
  let a := optimalCertificate (0 : ι → ZMod 2) (orthogonal W : Set (ι → ZMod 2))
  let c := boostedCertificate a D
  have hc : IsCertificate 0 (orthogonal V : Set (ι → ZMod 2)) c :=
    boostedCertificate_feasible (optimalCertificate_spec _ _).1 D hlarge
  have hcap (i : ι) : c i ≤ 1 := capWeights_le_one _ i
  have hmass : certificateMass c ≤ tau 0 (orthogonal W : Set (ι → ZMod 2)) +
      (Fintype.card ι : ℝ) / ((D : ℝ) + 1) := boostedCertificate_mass_le D
  have hdimr : (Module.finrank (ZMod 2) V : ℝ) ≤ (D : ℝ) * ell := by exact_mod_cast hdim
  have hnum := ResidualParameters.cost_lt_three_scale hr
  change (D : ℝ) * ell + (Fintype.card ι : ℝ) / ((D : ℝ) + 1) <
    3 * residualScale (Fintype.card ι) at hnum
  refine ⟨V, c, hVW, hdim, hc, hcap, ?_, ?_⟩ <;> linarith

/-- The strict K.8 slack is enough for the original rational-certificate claim. -/
theorem exists_residual_rational_subspace (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ V : Submodule (ZMod 2) (ι → ZMod 2), ∃ q : ι → ℚ,
      V ≤ W ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      IsCertificate 0 (orthogonal V : Set (ι → ZMod 2)) (fun i => (q i : ℝ)) ∧
      (Module.finrank (ZMod 2) V : ℝ) + certificateMass (fun i => (q i : ℝ)) ≤
        tau 0 (orthogonal W : Set (ι → ZMod 2)) + 3 * residualScale (Fintype.card ι) := by
  by_cases hr : Fintype.card ι = 0
  · let : IsEmpty ι := Fintype.card_eq_zero_iff.mp hr
    refine ⟨⊥, fun _ => 0, bot_le, ?_, ?_, ?_⟩
    · intro i
      norm_num
    · refine ⟨fun _ => by norm_num, ?_⟩
      intro y hy hy0
      exact False.elim (hy0 (Subsingleton.elim y 0))
    · simpa [certificateMass, hr] using tau_nonneg (0 : ι → ZMod 2)
        (orthogonal W : Set (ι → ZMod 2))
  · obtain ⟨V, a, hVW, _, ha, hcap, _, hstrict⟩ :=
      exists_residual_boosted_certificate W (by omega)
    have hB : certificateMass a < tau 0 (orthogonal W : Set (ι → ZMod 2)) +
        3 * residualScale (Fintype.card ι) - (Module.finrank (ZMod 2) V : ℝ) := by linarith
    obtain ⟨q, hq, hcert, hmass⟩ := exists_rational_certificate_of_mass_lt ha hcap hB
    exact ⟨V, q, hVW, hq, hcert, by linarith⟩

theorem geometricG_residual_upper (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricG W ≤ tau 0 (orthogonal W : Set (ι → ZMod 2)) + 3 * residualScale (Fintype.card ι) := by
  obtain ⟨V, q, hVW, _, hcert, hbound⟩ := exists_residual_rational_subspace W
  have ht := tau_le_certificate hcert
  have hG := geometricG_le hVW
  unfold linearObjective at hG
  linarith

/-- K.2: an actual independent-row matrix and a capped rational certificate for its kernel. -/
theorem exists_residual_independent_rational_matrix
    (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ b : ℕ, ∃ H : Matrix (Fin b) ι (ZMod 2), ∃ q : ι → ℚ,
      LinearIndependent (ZMod 2) H.row ∧ rowSpace H ≤ W ∧
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      IsCertificate 0 (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)) (fun i => (q i : ℝ)) ∧
      ((H.rank : ℝ) + certificateMass (fun i => (q i : ℝ)) ≤
        tau 0 (orthogonal W : Set (ι → ZMod 2)) + 3 * residualScale (Fintype.card ι)) ∧
      ∀ z : ι → ZMod 2,
        IsCertificate z ((fun y => y + z) '' (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)))
          (fun i => (q i : ℝ)) := by
  obtain ⟨V, q, hVW, hq, hcert, hbound⟩ := exists_residual_rational_subspace W
  obtain ⟨H, hlin, hrow, hrank⟩ := exists_independent_row_matrix V
  have hk : IsCertificate 0 (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)) (fun i => (q i : ℝ)) := by
    rw [← orthogonal_rowSpace, hrow]
    exact hcert
  refine ⟨Module.finrank (ZMod 2) V, H, q, hlin, by rwa [hrow], hq, hk, ?_, ?_⟩
  · simpa only [hrank] using hbound
  · intro z
    simpa only [zero_add] using
      (certificate_translate_iff (0 : ι → ZMod 2) z
        (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)) (fun i => (q i : ℝ))).mpr hk

/-- The dimension-zero convention in K.1, including the residual certificate. -/
theorem residual_zero_dimension_values (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : Fintype.card ι = 0) :
    tau 0 (orthogonal W : Set (ι → ZMod 2)) = 0 ∧
      geometricG W = 0 ∧ residualScale (Fintype.card ι) = 0 := by
  refine ⟨le_antisymm ?_ (tau_nonneg _ _), geometricG_of_card_zero W hr, by simp [hr]⟩
  simpa only [hr, Nat.cast_zero] using tau_le_card (0 : ι → ZMod 2) (orthogonal W : Set (ι → ZMod 2))

/-- Both one-dimensional knowledge spaces have G=1, as in the source boundary case. -/
theorem residual_one_dimension_G (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : Fintype.card ι = 1) : geometricG W = 1 := by
  apply le_antisymm
  · simpa only [hr, Nat.cast_one] using geometricG_le_card W
  · have h := geometricF_le_geometricG W
    rwa [geometricF_of_card_one W hr] at h

/-- The complete mathematical K.1--K.2 statement, with universal c₀=1/256
and an actual rational independent-matrix witness. -/
theorem appendix_K1 (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    (0 : ℝ) < 1 / 256 ∧
    (1 / 256 : ℝ) * (tau 0 (orthogonal W : Set (ι → ZMod 2)) + residualScale (Fintype.card ι)) ≤
      geometricG W ∧
    geometricG W ≤ tau 0 (orthogonal W : Set (ι → ZMod 2)) + 3 * residualScale (Fintype.card ι) ∧
    ∃ b : ℕ, ∃ H : Matrix (Fin b) ι (ZMod 2), ∃ q : ι → ℚ,
      LinearIndependent (ZMod 2) H.row ∧ rowSpace H ≤ W ∧
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      IsCertificate 0 (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)) (fun i => (q i : ℝ)) ∧
      ((H.rank : ℝ) + certificateMass (fun i => (q i : ℝ)) ≤
        tau 0 (orthogonal W : Set (ι → ZMod 2)) + 3 * residualScale (Fintype.card ι)) ∧
      ∀ z : ι → ZMod 2,
        IsCertificate z ((fun y => y + z) '' (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)))
          (fun i => (q i : ℝ)) :=
  ⟨by norm_num, residual_geometric_lower W, geometricG_residual_upper W,
    exists_residual_independent_rational_matrix W⟩

end
end PaperMath
