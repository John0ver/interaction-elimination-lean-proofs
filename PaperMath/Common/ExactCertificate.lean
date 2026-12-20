module

public import PaperMath.Common.VertexBasis
public import PaperMath.Common.CertificateSystem

/-! Every root has an exact optimal rational certificate. The optimizing
point is cut out by as many independent active rows as coordinates. -/
@[expose] public section
namespace PaperMath.RationalVertex
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι] (z : ι → ZMod 2) (C : Set (ι → ZMod 2))

theorem exact_optimum :
    ∃ v : ι → ℚ, (fun i => (v i:ℝ)) ∈ cappedCertificateSet z C ∧
      certificateMass (fun i => (v i:ℝ)) = tau z C ∧
      ∃ B : Module.Basis ι ℚ (ι → ℚ), ∀ i, B i ∈ active (lhs z C) (rhs z C) (fun i => (v i:ℝ)) := by
  let K := cappedCertificateSet z C ∩ {a | certificateMass a = tau z C}
  have hn : K.Nonempty := ⟨optimalCertificate z C,⟨(optimalCertificate_spec z C).1,
    (optimalCertificate_spec z C).2.1⟩,rfl⟩
  have hk : IsCompact K := (isCompact_cappedCertificateSet z C).inter_right
    (isClosed_eq continuous_certificateMass continuous_const)
  have hs : Continuous (squares (ι := ι)) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  obtain ⟨x,⟨hx,he⟩,hmax⟩ := hk.exists_isMaxOn hn hs.continuousOn
  change certificateMass x = tau z C at he
  have hf := full ((constraints z C x).mpr hx)
    (fun y hy => he.le.trans (tau_le_certificate ((constraints _ _ _).mp hy).1))
    (fun y hy ey => hmax ⟨(constraints _ _ _).mp hy,ey.trans he⟩)
  obtain ⟨v,hv⟩ := rational_point hf
  have ht : (fun i => (v i:ℝ)) = x := funext fun i => (hv i).symm
  refine ⟨v,?_⟩
  rw [ht]
  exact ⟨hx,he,basis hf⟩

theorem tau_rational : ∃ t : ℚ, (t:ℝ) = tau z C := by
  obtain ⟨v,_,he,_⟩ := exact_optimum z C
  exact ⟨∑ i, v i,by rw [Rat.cast_sum]; exact he⟩

end
end PaperMath.RationalVertex
