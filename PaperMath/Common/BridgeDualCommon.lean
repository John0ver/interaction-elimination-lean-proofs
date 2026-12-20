module

public import PaperMath.Common.BridgeDualRules

/-! B.35–B.37. Extract simultaneous compatibility and survival from a positive original mass and a deterministic witness. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

variable [Subsingleton E] (e : E) (j : Fin m)
    (s : List SignatureEvent) (π : History (BlockAnswer ι))

/-- Positive mass for the original signature supplies the entire
compatible and active original prefix. The other witness supplies the
same facts for its expert. No condition on its continuation is used. -/
theorem common (hq : 0 < X.q x s) (hy : X.replay e j x s (X.M.mulVec y)) :
    ∃ π, X.P.decodePrefix (X.answer x) j.val [] s = some π ∧ completed π = j.val ∧
      safe X.P (X.M.mulVec x) (X.M.mulVec y) e π := by
  have hn : (X.signed x (m-1) s).Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    simp [Experiment.q,he] at hq
  obtain ⟨π,hd,hcy,hay⟩ := hy
  obtain ⟨z,n,H,o,he,hs⟩ := hn
  obtain ⟨K,r,hK,_,hcx,ht,_⟩ := X.P.project_signed_trace _ _ _ _ (m-1) j.val
    (by omega) (fun _ => false) (fun _ _ _ _ => rfl) n _ _ H o he
  rw [hs,hd] at hK
  cases Option.some.inj hK
  have hx := X.P.active_at_submission _ _ _ _ _ _ _ _ _ _ ht
  have hj := X.P.chosen_completed _ _ _ _ _ _ _ _ _ _ ht
  rw [Subsingleton.elim z.1.2 e] at hcx hx
  exact ⟨_,hd,hj,hcx,hx,hcy,hay⟩

theorem compatible_all (hs : safe X.P (X.M.mulVec x) (X.M.mulVec y) e π) :
    compatible X.P π (X.M.mulVec x) = Set.univ ∧
      compatible X.P π (X.M.mulVec y) = Set.univ := by
  refine ⟨Set.eq_univ_of_forall fun f => ?_,Set.eq_univ_of_forall fun f => ?_⟩
  · rw [Subsingleton.elim f e]
    exact hs.1
  · rw [Subsingleton.elim f e]
    exact hs.2.2.1

end Dual

end
end PaperMath.Bridge
