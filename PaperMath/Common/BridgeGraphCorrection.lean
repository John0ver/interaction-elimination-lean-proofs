module

public import PaperMath.Common.BridgeFixedRun
public import PaperMath.Common.BridgeSingle
public import PaperMath.Appendix.L8

/-! The graph correction policy is a genuine fixed-label strategy in the original transcript model. Both private bits have exactly the displayed profile, giving all three infima in (L.46). -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript.Protocol Fees
variable {r n : ℕ}

open Graph Correction

theorem realize_graph {b g : ℕ} {p : Fin r → ℝ} {δ : ℝ}
    {H : Mat b r} {s : Bits b} {E : Correction.Test (Fin r)}
    (h : GraphTest H s p g δ E) :
    ∃ P : Program (Fin r) (Bits r), ∀ x, P.Gives p (observedBits x) (E.law x) E.output E.calls := by
  rcases h with ⟨z,_,_,rfl⟩ | ⟨hp,F,rfl⟩
  · refine ⟨Program.pure z,?_⟩
    intro x f
    rw [Program.pure_eval]
    change f z 0 = ∑ _ : ULift.{0} Unit, (1:ℝ) * f z 0
    simp
  · exact ⟨_,fun x => Program.fixedRun_gives (Graph.adjust H s) F hp x
      (Graph.samples δ) (Correction.retries r) (Correction.fallback r δ)⟩

variable {g : ℕ} {W : Workflow (Fin r) (Fin n) 1}

theorem graph_member (A : GraphLesson W g) (hr : A.act.Reliable) :
    A.profile ∈ (classes W).linear := by
  choose P hP using fun s => realize_graph (A.act.realized s)
  have h (x : Bits r) :
      (P (A.sketch.H.mulVec x)).eval W.p (observedBits x) (wrong x) ≤ W.δ := by
    rw [hP]
    have h' := hr x
    unfold Correction.Test.error at h'
    refine le_trans ?_ h'
    apply Finset.sum_le_sum
    intro u _
    by_cases he : (A.act.test (A.sketch.H.mulVec x)).output u = x <;>
      simp [wrong,he]
  have hf : Single.price W A.sketch.H P = A.profile := by
    funext x b
    rw [Single.price,Fintype.card_fin,hP]
    rfl
  exact hf ▸ Single.member W A.sketch.H P A.sketch.legal h

theorem cost_L46 (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    let S := classes W
    targetScale W/23360 ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      S.lin ≤ 2^50 * targetScale W :=
  Graph.cost_L46 h he hp (classes W) (presented W).ongoing (fun A hr _ => graph_member A hr)

end
end PaperMath.Bridge
