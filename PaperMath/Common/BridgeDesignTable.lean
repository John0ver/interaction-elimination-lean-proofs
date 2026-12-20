module

public import PaperMath.Common.BridgeLimitedFull

/-! Section N.1. In each row of the confidence table the stated upper fee and pathwise bound belong to the same initial or linear policy. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction FixedLesson Design
variable {ρ : Type*} {R : ℕ}

theorem complete_table_members (W : Workflow (Fin R) ρ 1)
    (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    let S := classes W
    let T := Limited.family W (hardCap R W.L)
    let X := W.γ * table R W.L (fullF R)
    let Y := W.γ * table R W.L (G R)
    X / (3*2^15) ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
    Y / (3*2^13) ≤ S.lin ∧
    (∃ f ∈ T.initial, S.pre ≤ worst f ∧ worst f ≤ 2^47 * X) ∧
    (∃ g ∈ T.linear, S.lin ≤ worst g ∧ worst g ≤ 2^47 * Y) := by
  intro S T X Y
  obtain ⟨ha,hb,_,hc,_⟩ := Bridge.complete_table W hm he hp
  obtain ⟨⟨f,hf,hu⟩,⟨g,hg,hv⟩⟩ := Full.capped_witnesses W hm he hp
  obtain ⟨_,hp',hl'⟩ := Limited.forget W (hardCap R W.L)
  obtain ⟨_,hX,_,hY⟩ := table_scales W he
  refine ⟨ha,hb,(Full.theorem_41 W hm he hp).2.2,hc,
    ⟨f,hf,?_,?_⟩,⟨g,hg,?_,?_⟩⟩
  · apply Fees.upper (a := nonlinear W / 2^15) _ (hp' hf)
    intro t h
    obtain ⟨P⟩ := (presented W).ongoing _ (S.initial_ongoing h)
    exact P.appendix_J37 hm he hp.1
  · exact ((worst_le _).mpr hu).trans (by change nonlinear W ≤ 2*X at hX; linarith only [hX])
  · apply Fees.upper (a := linear W / 2^13) _ (hl' hg)
    intro t h
    obtain ⟨P⟩ := (presented W).linear _ h
    exact P.appendix_J42 hm he hp.1
  · exact ((worst_le _).mpr hv).trans (by change linear W ≤ 2*Y at hY; linarith only [hY])

end
end PaperMath.Bridge
