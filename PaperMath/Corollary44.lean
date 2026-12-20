module

public import PaperMath.Appendix.F2

/-! Corollary 4.4. One family of pairs works for every price scale
and number of blocks, including the single-block comparison. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open Masked Fees FixedLesson CoordinateRecord Filter
open scoped Classical Topology

theorem corollary_44 :
    0 < ratioConstant ∧ Tendsto separation atTop atTop ∧
    ∃ C : ∀ r, Code r, Tendsto (fun r => ((C r).h:ℝ)/r) atTop (𝓝 0) ∧
      ∀ r, 256 ≤ r → ∃ S : Finset (Fin r),
        (C r).H.rank = (C r).h ∧ (revelation S).rank = (C r).h ∧
        ((C r).h:ℝ) ≤ 4 * residualScale r ∧
        ∀ (m : ℕ) (γ : ℝ) (B : Setup m r γ),
          let D := C r
          let W := B.job D.H 0
          let V := B.coordJob (revelation S)
          W.M.rank = m * D.h ∧ V.M.rank = m * D.h ∧
          B.CodedResult D 0 ∧ B.CoordinateResult D 0 (revelation S) := by
  let C : ∀ r, Code r := fun r => Classical.choice (code_exists r)
  refine ⟨ratio_pos,separation_grows,C,sublinear_rank C,?_⟩
  intro r hr
  obtain ⟨hu,hv⟩ := (C r).appendix_F32 hr
  obtain ⟨S,hs⟩ := coordinates (by omega : (C r).h ≤ r)
  refine ⟨S,(C r).rank,(CoordinateRecord.rank S).trans hs,hu,?_⟩
  intro m γ B
  have hcode := B.coded_result hr (C r) 0
  have hcoord := B.coordinate_result hr (C r) 0 (row_eq S) hs
  have hrank : (records (revelation S) (0 : Mask m r S)).rank = m * (C r).h := by
    rw [Masked.rank _ _ (CoordinateRecord.independent S),Fintype.card_coe,hs]
  exact ⟨hcode.2.1,hrank,hcode,hcoord⟩

/-- The same comparison after taking the three infima over presented
classes. Neither optimal protocol has to attain its infimum. -/
theorem equation_45 {r m : ℕ} {γ : ℝ} (B : Setup m r γ) (hr : 256 ≤ r)
    (C : Code r) (S : Finset (Fin r)) (hs : S.card = C.h)
    (A D : Classes (Pos m r)) (ha : (B.coordJob (revelation S)).Presented A)
    (hd : (B.job C.H 0).Presented D) (hne : A.ongoing.Nonempty)
    (P : (B.job C.H 0).Scheme (spaces C.H m))
    (hp : (B.job C.H 0).Performance P ((m:ℝ)*residualScale r))
    (hmem : (B.job C.H 0).schemeProfile P ∈ D.linear) :
    coordConstant * γ * ((m:ℝ)*r) ≤ A.ad ∧
    0 < D.ad ∧ D.ad ≤ D.pre ∧ D.pre ≤ D.lin ∧
    D.lin ≤ constant * γ * ((m:ℝ)*residualScale r) ∧
    ratioConstant * separation r ≤ A.ad / D.ad := by
  have hh : 2 * S.card ≤ r := hs.symm ▸ (C.appendix_F32 hr).2.le
  obtain ⟨⟨h0,_⟩,h1,h2,_,h3⟩ := B.coded_infimum C 0 D hd P hp hmem
  refine ⟨?_,h0,h1,h2,h3,B.appendix_F37 C 0 (row_eq S) hh A D ha hd hne P hp hmem⟩
  apply lower hne
  intro f hf
  obtain ⟨T⟩ := ha.ongoing f hf
  exact B.coordinate_direct (row_eq S) hh f _ T

end
end PaperMath.BCH
