module

public import PaperMath.Common.BridgeExamples
public import PaperMath.Corollary44

/-! Corollary F.2 and (4.5). The coded and coordinate protocols have the same sensors and differ only in the public record. No abstract policy membership assumption is required. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson BCH Masked CoordinateRecord
variable {r m : ℕ} {γ : ℝ} {κ : Type*}

variable (B : Setup m r γ) (C : Code r) (Q : Mask m r (Fin C.h))

theorem coded :
    let W := B.job C.H Q
    let S := classes W
    (0 < S.ad ∧ small * γ * ((m:ℝ) * Real.sqrt r / 4) ≤ S.ad) ∧
    S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
    γ * ((m:ℝ)*residualScale r) / 1024 ≤ S.lin ∧
    S.lin ≤ constant * γ * ((m:ℝ)*residualScale r) ∧
    ∃ P : Strategy W (Rows W (spaces C.H m) → ZMod 2),
      Taught W (rawLesson C.H Q C.independent) P ∧
      worst P.fees ≤ constant * γ * ((m:ℝ)*residualScale r) := by
  let W := B.job C.H Q
  have ht : 1 ≤ (m:ℝ) * residualScale r := uniform_U (m := m) (r := r) ▸ W.one_le_uSum
  obtain ⟨P,hP,hf⟩ := taught_access W (rawLesson C.H Q C.independent) ht
    (B.coded_access C Q) (C.charge B.pos)
  obtain ⟨ha,h1,h2,h3⟩ := bounds (W := W) (fun q => B.coded_lower C Q q false) hP.member hf
  have hm (f) (h : f ∈ (classes W).linear) : γ * ((m:ℝ)*residualScale r) / 1024 ≤ worst f :=
    B.coded_linear_lower C Q f false ((presented W).linear f h).some
  have hg := B.positive
  have hmo := B.blocks
  have hro := B.pos
  have hs := small_pos
  exact ⟨⟨lt_of_lt_of_le (by positivity) ha,ha⟩,h1,h2,
    Fees.lower ⟨_,hP.member⟩ hm,h3,P,hP,hf⟩

variable {H : Matrix κ (Fin r) (ZMod 2)} {S : Finset (Fin r)}

theorem coordinate (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (hh : 2 * S.card ≤ r) :
    let A := classes (B.coordJob H)
    coordConstant * γ * ((m:ℝ)*r) ≤ A.ad ∧ A.ad ≤ A.pre ∧ A.pre ≤ A.lin ∧
      A.lin ≤ 112 * γ * ((m:ℝ)*r) := by
  obtain ⟨_,hm,hf⟩ := Majority.witness (B.coordJob H) (B.matched_job H 0).2 (B.log_job H 0)
  apply bounds (fun q => B.coordinate_direct he hh q false) hm
  apply (worst_le _).mpr
  intro x b
  simpa only [Masked.card,Nat.cast_mul,show (B.coordJob H).γ = γ from rfl] using hf x b

theorem separation_ratio (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (hh : 2 * S.card ≤ r) :
    ratioConstant * separation r ≤ (classes (B.coordJob H)).ad / (classes (B.job C.H Q)).ad := by
  obtain ⟨⟨h0,_⟩,h1,h2,_,h3,_⟩ := coded B C Q
  exact (le_div_iff₀ h0).mpr
    (ratio_bound B.pos (coordinate B he hh).1 (h1.trans (h2.trans h3)))

theorem equation_45 (hr : 256 ≤ r) (S : Finset (Fin r)) (hs : S.card = C.h) :
    let A := classes (B.coordJob (revelation S))
    let D := classes (B.job C.H 0)
    coordConstant * γ * ((m:ℝ)*r) ≤ A.ad ∧
    0 < D.ad ∧ D.ad ≤ D.pre ∧ D.pre ≤ D.lin ∧
    D.lin ≤ constant * γ * ((m:ℝ)*residualScale r) ∧
    ratioConstant * separation r ≤ A.ad / D.ad := by
  have hh : 2 * S.card ≤ r := hs.symm ▸ (C.appendix_F32 hr).2.le
  obtain ⟨⟨h0,_⟩,h1,h2,_,h3,_⟩ := coded B C 0
  exact ⟨(coordinate B (row_eq S) hh).1,h0,h1,h2,h3,separation_ratio B C 0 (row_eq S) hh⟩

end
end PaperMath.Bridge
