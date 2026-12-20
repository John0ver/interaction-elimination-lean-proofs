module

public import PaperMath.Common.RationalScore
public import PaperMath.Common.GeometricInitialLesson

/-! The rational-score choice in F.7 feeds the same translate-cover
argument D.1. The decoded cells have rational certificates at every
reachable root and the encoder sees only the offset record. -/
@[expose] public section
namespace PaperMath.RationalVertex
noncomputable section
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem decoded (Q : Matrix κ ι (ZMod 2)) (hQ : Q.rank = Fintype.card κ)
    (hr : 1 ≤ Fintype.card ι) :
    ∃ C, AdmissibleCell (rowSpace Q) C ∧
      (∀ D, AdmissibleCell (rowSpace Q) D → score C ≤ score D) ∧
    ∃ B : ℕ, (B:ℝ) ≤ cellDeficit C + Real.logb 2 ((Fintype.card ι:ℝ) + 1) + 3 ∧
      (B:ℝ) ≤ 10 * geometricF (rowSpace Q) ∧
    ∃ (encode : (κ → ZMod 2) → (Fin B → ZMod 2))
      (decode : (Fin B → ZMod 2) → (κ → ZMod 2) → Set (ι → ZMod 2)),
      (∀ x d, x ∈ decode (encode (Q.mulVec x + d)) d) ∧
      ∀ label d z, z ∈ decode label d → ∃ v : ι → ℚ,
        IsCertificate z (decode label d) (fun i => (v i:ℝ)) ∧
        certificateMass (fun i => (v i:ℝ)) ≤ 2 * meanCertificate C ∧
        certificateMass (fun i => (v i:ℝ)) ≤ 4 * geometricF (rowSpace Q) := by
  obtain ⟨C,had,hmin,_,h1,h2⟩ := minimizer (rowSpace Q) hr
  obtain ⟨B,hb,enc,dec,hcontains,hcert⟩ := appendix_D1 Q hQ C had.1 had.2
  unfold cellObjective at h1
  have hg := one_le_geometricF (rowSpace Q) hr
  have hl := logb_dimension_le_geometricF (rowSpace Q) hr
  refine ⟨C,had,hmin,B,hb,by linarith only [hb,h1,h2,hg,hl,meanCertificate_nonneg C],
    enc,dec,hcontains,?_⟩
  intro label d z hz
  obtain ⟨v,hv,he,_⟩ := exact_optimum z (dec label d)
  have h := he.le.trans (hcert label d z hz)
  exact ⟨v,hv.1,h,by linarith only [h,h1,h2,cellDeficit_nonneg had.1]⟩

end
end PaperMath.RationalVertex
