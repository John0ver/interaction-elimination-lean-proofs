module

public import PaperMath.Common.BCHSpace
public import PaperMath.Common.LinearStageLessons

/-! F.28. Only the information coordinates carry the BCH check space.
On every omitted coordinate assign unit weight. This also covers h = 0. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

abbrev dim (W : Submodule (ZMod 2) (ι → ZMod 2)) := Module.finrank (ZMod 2) W

/-- Includes the information positions, the isomorphism given by
restriction and the smaller check space used for the public lesson. -/
structure Lift (W : Submodule (ZMod 2) (ι → ZMod 2)) where
  a : Fin (dim W) ↪ ι
  e : W ≃ₗ[ZMod 2] (Fin (dim W) → ZMod 2)
  restrict : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k)
  S : Submodule (ZMod 2) (Fin (dim W) → ZMod 2)
  check : CheckSpace (dim W) S

theorem exists_lift (W : Submodule (ZMod 2) (ι → ZMod 2)) : Nonempty (Lift W) := by
  obtain ⟨a,e,he⟩ := exists_informationCoordinates W
  obtain ⟨S,hS⟩ := check_space (dim W)
  exact ⟨a,e,he,S,hS⟩

namespace Lift
variable {W : Submodule (ZMod 2) (ι → ZMod 2)} (D : Lift W)

def V := coordinateLift D.e D.S

def weight := liftCertificateWeights D.a (fun _ => (1:ℝ)/distance (dim W))

omit [Fintype ι] in
theorem legal : D.V ≤ W := coordinateLift_le D.e D.S

theorem certificate : IsCertificate 0 (orthogonal D.V : Set (ι → ZMod 2)) D.weight :=
  coordinateLift_certificate D.a D.e D.restrict D.S _ D.check.2.2

theorem mass : certificateMass D.weight =
    (Fintype.card ι:ℝ) - dim W + (dim W:ℝ) / distance (dim W) := by
  rw [weight,liftCertificateWeights_mass]
  simp [certificateMass,div_eq_mul_inv]

omit [Fintype ι] in
theorem rank : dim D.V = dim D.S := coordinateLift_finrank D.e D.S

theorem explicit_cost :
    (dim D.V:ℝ) + certificateMass D.weight ≤
      (Fintype.card ι:ℝ) - dim W + 4 * residualScale (Fintype.card ι) := by
  have hl := scale_mono (show dim W ≤ Fintype.card ι by simpa [dim] using W.finrank_le)
  rw [D.rank,weight,liftCertificateWeights_mass,Fintype.card_fin]
  unfold dim
  linarith only [hl,D.check.cost]

theorem appendix_F28 :
    linearObjective D.V ≤
      (Fintype.card ι:ℝ) - dim W + 4 * residualScale (Fintype.card ι) := by
  exact le_trans (add_le_add le_rfl (tau_le_certificate D.certificate)) D.explicit_cost

end Lift
end
end PaperMath.BCH
