module

public import PaperMath.Common.BCHCoordinate

/-! F.37 and equation 4.5. The product form is valid for the actual
constructed lesson against each coordinate policy without any attainment
assumption. The quotient form below also applies to infima. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open Masked Fees FixedLesson LinearStageExecution CoordinateRecord
open scoped Classical
variable {r m : ℕ} {γ : ℝ} {κ : Type*}

def ratioConstant := coordConstant / constant

theorem ratio_pos : 0 < ratioConstant := div_pos coord_pos constant_pos

theorem separation_product (hr : 1 ≤ r) : separation r * residualScale r = r := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hn := zero_lt_one.trans_le (one_le_logb_two_succ hr)
  have hh : 0 < residualScale r := by unfold residualScale; positivity
  rw [separation_eq hr,inv_div,div_mul_cancel₀ _ hh.ne']

theorem ratio_bound (hr : 1 ≤ r) {a b : ℝ}
    (ha : coordConstant * γ * ((m:ℝ)*r) ≤ a)
    (hb : b ≤ constant * γ * ((m:ℝ)*residualScale r)) :
    ratioConstant * separation r * b ≤ a := by
  have hu : 0 ≤ separation r := Real.sqrt_nonneg _
  apply le_trans (mul_le_mul_of_nonneg_left hb (mul_nonneg ratio_pos.le hu))
  apply le_trans _ ha
  have hn := constant_pos
  unfold ratioConstant
  apply le_of_eq
  calc
    _ = (coordConstant / constant * constant) * γ *
        ((m:ℝ) * (separation r * residualScale r)) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hn.ne',separation_product hr]

namespace Setup
variable (B : Setup m r γ) (C : Code r) (Q : Mask m r (Fin C.h))

theorem coded_infimum (D : Classes (Pos m r)) (hd : (B.job C.H Q).Presented D)
    (P : (B.job C.H Q).Scheme (spaces C.H m))
    (hp : (B.job C.H Q).Performance P ((m:ℝ)*residualScale r))
    (hmem : (B.job C.H Q).schemeProfile P ∈ D.linear) :
    (0 < D.ad ∧ small * γ * ((m:ℝ) * Real.sqrt r / 4) ≤ D.ad) ∧
    D.ad ≤ D.pre ∧ D.pre ≤ D.lin ∧
    γ * ((m:ℝ)*residualScale r) / 1024 ≤ D.lin ∧
    D.lin ≤ constant * γ * ((m:ℝ)*residualScale r) := by
  let W := B.job C.H Q
  have hl (f) (hf : f ∈ D.ongoing) :
      small * γ * ((m:ℝ)*Real.sqrt r / 4) ≤ worst f := by
    obtain ⟨T⟩ := hd.ongoing f hf
    exact B.coded_lower C Q f _ T
  have hm (f) (hf : f ∈ D.linear) :
      γ * ((m:ℝ)*residualScale r) / 1024 ≤ worst f := by
    obtain ⟨T⟩ := hd.linear f hf
    exact B.coded_linear_lower C Q f _ T
  have hne : D.linear.Nonempty := ⟨_,hmem⟩
  have ha := lower (hne.mono (D.linear_initial.trans D.initial_ongoing)) hl
  obtain ⟨h1,h2⟩ := D.equation_22 hl hne
  have hg := B.positive
  have hmo := B.blocks
  have hro := B.pos
  have hs := small_pos
  exact ⟨⟨lt_of_lt_of_le (by positivity) ha,ha⟩,h1,h2,lower hne hm,
    (upper hm hmem).trans (Workflow.Performance.worst_le W hp)⟩

variable {H : Matrix κ (Fin r) (ZMod 2)} {S : Finset (Fin r)}

theorem appendix_F37 (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (hh : 2*S.card ≤ r) (A D : Classes (Pos m r))
    (ha : (B.coordJob H).Presented A) (hd : (B.job C.H Q).Presented D)
    (hne : A.ongoing.Nonempty)
    (P : (B.job C.H Q).Scheme (spaces C.H m))
    (hp : (B.job C.H Q).Performance P ((m:ℝ)*residualScale r))
    (hmem : (B.job C.H Q).schemeProfile P ∈ D.linear) :
    ratioConstant * separation r ≤ A.ad / D.ad := by
  obtain ⟨⟨hdp,_⟩,h1,h2,_,h3⟩ := B.coded_infimum C Q D hd P hp hmem
  apply (le_div_iff₀ hdp).mpr
  apply ratio_bound B.pos _ (h1.trans (h2.trans h3))
  apply lower hne
  intro f hf
  obtain ⟨T⟩ := ha.ongoing f hf
  exact B.coordinate_direct he hh f _ T

theorem separation_direct (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (hh : 2*S.card ≤ r) :
    let W := B.job C.H Q
    ∃ P : W.Scheme (spaces C.H m), P.lesson = rawLesson C.H Q C.independent ∧
      W.Performance P ((m:ℝ)*residualScale r) ∧
      ∀ f b, (B.coordJob H).Presentation f b →
        coordConstant * γ * ((m:ℝ)*r) ≤ worst f ∧
        ratioConstant * separation r * worst (W.schemeProfile P) ≤ worst f := by
  obtain ⟨P,hp,hu⟩ := B.coded_lesson C Q
  refine ⟨P,hp,hu,?_⟩
  intro f b T
  have hl := B.coordinate_direct he hh f b T
  exact ⟨hl,ratio_bound B.pos hl (Workflow.Performance.worst_le _ hu)⟩

end Setup
end
end PaperMath.BCH
