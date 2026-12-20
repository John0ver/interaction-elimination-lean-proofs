module

public import PaperMath.Common.LinearPacking
public import PaperMath.Common.PackingAsymptotics
public import PaperMath.Common.CubeCertificates
public import PaperMath.Common.GeometricBasicBounds

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]
noncomputable section
open scoped Classical

theorem zero_codimension_eq_top (D : Submodule (ZMod 2) (ι → ZMod 2))
    (hzero : Fintype.card ι - Module.finrank (ZMod 2) D = 0) : D = ⊤ := by
  have hle : Module.finrank (ZMod 2) D ≤ Fintype.card ι := by
    simpa using Submodule.finrank_le D
  apply Submodule.eq_top_of_finrank_eq
  simpa using (show Module.finrank (ZMod 2) D = Fintype.card ι by omega)

theorem zero_codimension_certificate_mass (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a)
    (hzero : Fintype.card ι - Module.finrank (ZMod 2) D = 0) :
    (Fintype.card ι : ℝ) ≤ certificateMass a := by
  have hD := zero_codimension_eq_top D hzero
  have hau : IsCertificate (0 : ι → ZMod 2) Set.univ a := by simpa [hD] using ha
  simpa only [tau_univ] using tau_le_certificate hau

/-- Lemma G.1, final PDF physical page 56, with the explicit universal constant
1/128. It applies to every feasible nonnegative weight vector. The proof uses
the independently proved finite packing bound, and includes dimension zero. -/
theorem appendix_G1 (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a) :
    (1 / 128 : ℝ) * Real.sqrt ((Fintype.card ι : ℝ) *
      Real.logb 2 ((Fintype.card ι : ℝ) + 1)) ≤
      (Fintype.card ι - Module.finrank (ZMod 2) D : ℕ) + certificateMass a := by
  by_cases hr : 1 ≤ Fintype.card ι
  · exact packing_sqrt_lower hr ha.mass_nonneg
      (zero_codimension_certificate_mass D ha)
      (packing_entropy_tradeoff D ha)
  · have hzero : Fintype.card ι = 0 := by omega
    simpa [hzero] using ha.mass_nonneg

theorem orthogonal_codimension (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    Fintype.card ι - Module.finrank (ZMod 2) (orthogonal V) =
      Module.finrank (ZMod 2) V := by
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := coordinatePairing (K := ZMod 2) (ι := ι)) V
  rw [coordinatePairing_nondegenerate.ker_eq_bot, inf_bot_eq] at hsum
  have hd : Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) (orthogonal V) =
      Fintype.card ι := by
    simp at hsum
    convert hsum using 2
    congr 1
  omega

/-- G.1 applied to the attained minimizing teaching subspace proves the lower
half of the fixed-linear asymptotic estimate in (A.8). -/
theorem geometricG_packing_lower (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    (1 / 128 : ℝ) * Real.sqrt ((Fintype.card ι : ℝ) *
      Real.logb 2 ((Fintype.card ι : ℝ) + 1)) ≤ geometricG W := by
  let V := optimalSubspace W
  have h := appendix_G1 (orthogonal V)
    (optimalCertificate_spec 0 (orthogonal V : Set (ι → ZMod 2))).1
  rw [orthogonal_codimension] at h
  exact h

end
end PaperMath
