module

public import PaperMath.Common.BridgeFull
public import PaperMath.Common.DesignTable
public import PaperMath.Common.DesignPower

/-! Table N.1 and the explicit power-check strategy in the actual transcript classes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction FixedLesson Design
variable {R : ℕ} {ρ : Type*} (W : Workflow (Fin R) ρ 1)

theorem complete_table (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched)
    :
    let S := classes W
    let X := W.γ * table R W.L (fullF R)
    let Y := W.γ * table R W.L (G R)
    X / (3*2^15) ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ 2^47 * X ∧
    Y / (3*2^13) ≤ S.lin ∧ S.lin ≤ 2^47 * Y := by
  obtain ⟨⟨h1,h2,h3⟩,⟨h4,h5⟩,_⟩ := Full.theorem_41 W hm he hp
  obtain ⟨a,b,c,d⟩ := table_scales W he
  exact ⟨by linarith only [a,h1],h2,by linarith only [b,h3],
    by linarith only [c,h4],by linarith only [d,h5]⟩


theorem power_cost (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (hl : Real.log R ≤ W.L) (ha : residualScale R ≤ acquisition R W.L) :
    let S := classes W
    ∃ (B : PowerRows R (radius R (precision W.δ))) (P : Correction.Lesson (Fin R) W.p W.δ),
      P.bits = B.h ∧ HEq P.H B.H ∧ P.Reliable ∧ P.Capped (hardCap R W.L) ∧
      lessonProfile W P ∈ S.linear ∧ worst (lessonProfile W P) ≤ 2^63 * S.ad ∧
      worst (lessonProfile W P) ≤ 2^63 * S.pre := by
  obtain ⟨B,P,h1,h2,h3,h4,h5,_⟩ := power_against_every.{_,0,0} W hm he hp hl ha
  have hmem : lessonProfile W P ∈ (classes W).linear :=
    correction_member W P (by rw [hm]; exact le_top) h3
  obtain ⟨⟨hu,hp',_⟩,_,_⟩ := Full.theorem_41 W hm he hp
  exact ⟨B,P,h1,h2,h3,h4,hmem,by linarith only [h5,hu],by linarith only [h5,hu,hp']⟩

end
end PaperMath.Bridge
