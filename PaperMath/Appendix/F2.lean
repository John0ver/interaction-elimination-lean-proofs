module

public import PaperMath.Common.BCHSeparation

/-! Corollary F.2, physical pages 51–54. The code and all of its
bounds are uniform in the masks and in the number of repeated blocks. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open Masked Fees FixedLesson LinearStageExecution CoordinateRecord
open scoped Classical
variable {r m : ℕ} {γ : ℝ} {κ : Type*}

namespace Setup
universe a e t

def CodedResult (B : Setup m r γ) (C : Code r) (Q : Mask m r (Fin C.h)) : Prop :=
  let W := B.job C.H Q
  LinearIndependent (ZMod 2) W.M.row ∧ W.M.rank = m*C.h ∧
  Fintype.card (Pos m r) - W.M.rank = m*(r-C.h) ∧
  m*r ≤ 2 * (Fintype.card (Pos m r) - W.M.rank) ∧
  W.Matched ∧ GeometricConfidenceBranch (Fintype.card (Pos m r)) W.phi W.proposal W.residual W.L ∧
  (∀ f b, Workflow.Presentation.{a,e} W f b → small * γ * ((m:ℝ) * Real.sqrt r / 4) ≤ worst f) ∧
  (∃ T : W.Initial, worst (initialProfile T) ≤ D2.feeConstant * γ * W.phi ∧
    ∀ f b, Workflow.Presentation.{a,e} W f b →
      worst (initialProfile T) ≤ (D2.feeConstant / small) * worst f) ∧
  ∃ P : W.Scheme (spaces C.H m), P.lesson = rawLesson C.H Q C.independent ∧
    W.Performance P ((m:ℝ)*residualScale r) ∧
    ∀ f b, Workflow.LinearPresentation.{t,_,_,a,e} W f b →
      γ * ((m:ℝ)*residualScale r) / 1024 ≤ worst f ∧
      worst (W.schemeProfile P) ≤ 1024 * constant * worst f

theorem coded_result (B : Setup m r γ) (hr : 256 ≤ r) (C : Code r)
    (Q : Mask m r (Fin C.h)) : B.CodedResult C Q := by
  obtain ⟨h1,h2,h3,_⟩ := C.high_nullity Q hr
  exact ⟨Masked.independent C.H Q C.independent,h1,h2,h3,B.matched_job C.H Q,
    B.coded_branch C Q,B.appendix_F36 C Q⟩

def CoordinateResult (B : Setup m r γ) (C : Code r) (Q : Mask m r (Fin C.h))
    (H : Matrix κ (Fin r) (ZMod 2)) : Prop :=
  let W := B.job C.H Q
  let V := B.coordJob H
  V.stage = W.stage ∧ V.p = W.p ∧ V.δ = W.δ ∧ V.w = W.w ∧ V.γ = W.γ ∧
  V.Matched ∧ GeometricConfidenceBranch (Fintype.card (Pos m r)) V.phi V.proposal V.residual V.L ∧
  MajorityValid V ∧ worst (majorityProfile V.stage V.p V.δ V.w) ≤ 112 * γ * ((m:ℝ)*r) ∧
  ∃ P : W.Scheme (spaces C.H m), P.lesson = rawLesson C.H Q C.independent ∧
    W.Performance P ((m:ℝ)*residualScale r) ∧
    ∀ f b, Workflow.Presentation.{a,e} V f b →
      coordConstant * γ * ((m:ℝ)*r) ≤ worst f ∧
      ratioConstant * separation r * worst (W.schemeProfile P) ≤ worst f

theorem coordinate_result (B : Setup m r γ) (hr : 256 ≤ r) (C : Code r)
    (Q : Mask m r (Fin C.h)) {S : Finset (Fin r)} {H : Matrix κ (Fin r) (ZMod 2)}
    (he : rowSpace H = coordinateSpace (S : Set (Fin r))) (hs : S.card = C.h) :
    B.CoordinateResult C Q H := by
  have hh : 2 * S.card ≤ r := by rw [hs]; exact (C.appendix_F32 hr).2.le
  obtain ⟨ha,hb⟩ := B.coordinate_upper H
  exact ⟨rfl,rfl,rfl,rfl,rfl,B.matched_job H 0,B.coordinate_branch he hh,ha,hb,
    B.separation_direct C Q he hh⟩

end Setup

theorem coordinates {h : ℕ} (hh : h ≤ r) : ∃ S : Finset (Fin r), S.card = h := by
  let e : Fin h ↪ Fin r :=
    ⟨fun a => ⟨a.val,a.isLt.trans_le hh⟩,fun _ _ he => Fin.ext (congrArg (fun z : Fin r => z.val) he)⟩
  exact ⟨Finset.univ.map e, by simp⟩

/-- The same code works for every m ≥ 1. In particular the last clause
gives the single-block equal-rank comparison at γ=1 for every coordinate
matrix of the indicated span, even when its rows are redundant. -/
theorem appendix_F2 (hr : 256 ≤ r) (hm : 1 ≤ m) :
    let B : Setup m r 1 := ⟨hm,by omega,by norm_num⟩
    0 < ratioConstant ∧
    (32 * scale m r ≤ L m r ∧ L m r ≤ 128 * scale m r) ∧
    price m r * L m r = Real.log 2 ∧
    ∃ C : Code r, C.H.rank = C.h ∧ (C.h:ℝ) ≤ 4 * residualScale r ∧ 2 * C.h < r ∧
      (∀ Q, B.CodedResult C Q) ∧
      (∀ (S : Finset (Fin r)) (H : Matrix κ (Fin r) (ZMod 2)),
        rowSpace H = coordinateSpace (S : Set (Fin r)) → S.card = C.h →
          ∀ Q, B.CoordinateResult C Q H) ∧
      ∃ S : Finset (Fin r), (revelation S).rank = C.H.rank ∧
        ∀ Q, B.CoordinateResult C Q (revelation S) := by
  let B : Setup m r 1 := ⟨hm,by omega,by norm_num⟩
  obtain ⟨C⟩ := code_exists r
  obtain ⟨hu,hv⟩ := C.appendix_F32 hr
  obtain ⟨S,hs⟩ := coordinates (by omega : C.h ≤ r)
  exact ⟨ratio_pos,appendix_F42 m B.pos,price_eq hm B.pos,C,C.rank,hu,hv,
    B.coded_result hr C,fun _ _ he ht Q => B.coordinate_result hr C Q he ht,
    S,by rw [CoordinateRecord.rank,C.rank,hs],fun Q =>
      B.coordinate_result hr C Q (row_eq S) hs⟩

end
end PaperMath.BCH
