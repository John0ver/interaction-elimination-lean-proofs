module

public import PaperMath.Common.BridgeICodeRatio

/-! I.4–I.6 and the consequence for one block. Rank equality, the actual minimum distance, the uniform certificate, both charges and the fee ratio. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson BCH Masked LinearStageExecution CoordinateRecord


namespace CodeCase
variable {r d : ℕ} {κ : Type*}
variable (B : Data r) (C : Code r)
  (hreg : D2.Regime C.single Masked.stage B.δ)
  (hp : B.γ/2 ≤ B.w * Real.log (1/B.δ)) (hp' : B.w * Real.log (1/B.δ) ≤ 2*B.γ)

include hreg hp hp' in
theorem equal_rank_comparison (hr : 256 ≤ r) (S : Finset (Fin r)) (hs : S.card = C.h) :
    let A := job B (revelation S)
    let D := job B C.H
    A.M.rank = D.M.rank ∧ D.M.rank = C.h ∧
    (∃ d, C.Minimum d ∧ separation r/4 ≤ (d:ℝ) ∧
      IsCertificate 0 (orthogonal (rowSpace C.H) : Set (Fin r → ZMod 2))
        (fun _ => (1:ℝ)/d) ∧
      (classes D).lin ≤ C.directFee d B.δ B.w B.γ ∧
      C.directFee d B.δ B.w B.γ ≤ constant * B.γ * residualScale r) ∧
    7 * B.γ / (32 * Real.log 7) * ((r-C.h:ℕ):ℝ) ≤ (classes A).ad ∧
    0 < (classes D).ad ∧ (classes D).ad ≤ (classes D).lin ∧
    ratioConstant * separation r ≤ (classes A).ad / (classes D).ad := by
  intro A D
  have ha : A.M.rank = C.h := by
    rw [show A.M = records (revelation S) (0 : Mask 1 r S) from rfl,
      Masked.rank _ _ (CoordinateRecord.independent S),one_mul,Fintype.card_coe,hs]
  have hb : D.M.rank = C.h := by
    rw [show D.M = records C.H (0 : Mask 1 r (Fin C.h)) from rfl,
      Masked.rank _ _ C.independent,one_mul,Fintype.card_fin]
  obtain ⟨d,hd,_,hsd,_⟩ := C.appendix_I4 hr
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := actual_I5 B hd hreg hp'
  refine ⟨ha.trans hb.symm,hb,⟨d,hd,hsd,hd.certificate,h₃,h₄⟩,?_,h₀,h₁.trans h₂,
    independent_ratio B hd hreg hp hp' (row_eq S) hs hr⟩
  simpa only [hs] using coordinate_charge B hp (row_eq S) (small_risk B hd hreg)
end CodeCase

end
end PaperMath.Bridge
