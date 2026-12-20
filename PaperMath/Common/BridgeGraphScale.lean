module

public import PaperMath.Common.BridgeGraphSelect
public import PaperMath.Common.BridgeGraphLower

/-! L.46–L.48. Charge the same selected matrix and compare all three infima with and without the observation limit. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph JIsolation
variable {n r g : ℕ} {W : Workflow (Fin r) (Fin n) 1}

/-- L.46–L.48 on the prescribed rows. Removing every policy that can
exceed the cap preserves the two-sided estimate as well. -/
theorem selected_L46 (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    let S := classes W
    let T := Limited.family W (Correction.hardCap r W.L)
    ∃ A : GraphLesson W g, SelectedGraph A ∧ A.act.Reliable ∧ A.act.Capped ∧
      A.profile ∈ T.linear ∧
      (∃ C : Mat A.sketch.bits n, ∀ x, C.mulVec (W.M.mulVec x) = A.sketch.H.mulVec x) ∧
      targetScale W/23360 ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      S.lin ≤ T.lin ∧ T.ad ≤ T.pre ∧ T.pre ≤ T.lin ∧
      S.ad ≤ T.ad ∧ S.pre ≤ T.pre ∧ T.lin ≤ worst A.profile ∧
      worst A.profile ≤ W.γ * A.sketch.H.rank + W.w * graphCharge r g W.L ∧
      W.γ * A.sketch.H.rank + W.w * graphCharge r g W.L ≤
        2^45 * W.γ * (mass W.M + acquisition r W.L) ∧
      2^45 * W.γ * (mass W.M + acquisition r W.L) ≤ 2^50 * targetScale W := by
  intro S T
  obtain ⟨A,hA,hr,hc,hm,hb1,hb2,hu⟩ := selected_L47 h he
  have hj := Limited.forget W (Correction.hardCap r W.L)
  have hs : A.profile ∈ S.linear := hj.2.2 hm
  have hl (u) (hx : u ∈ S.ongoing) : targetScale W/23360 ≤ worst u :=
    lower_L46 h he hp u false ((presented W).ongoing u hx).some
  have ht (u) (hx : u ∈ T.ongoing) := hl u (hj.1 hx)
  have htr : ∀ u ∈ T.linear, targetScale W/23360 ≤ worst u :=
    fun u hx => ht u (T.initial_ongoing (T.linear_initial hx))
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  obtain ⟨hm1,hm2,hm3,_⟩ := cost_L46 h he hp
  obtain ⟨h1,h2⟩ := T.equation_22 ht ⟨_,hm⟩
  refine ⟨A,hA,hr,hc,hm,A.encoding.2.2,hm1,hm2,hm3,
    lower ⟨_,hm⟩ ?_,h1,h2,lower ⟨_,T.initial_ongoing (T.linear_initial hm)⟩ ?_,
    lower ⟨_,T.linear_initial hm⟩ ?_,upper htr hm,hu,
    h.graph_price hL W.wpos W.γpos hp.2 (hb1.trans hb2),?_⟩
  · intro u hx
    exact upper (fun v hv => hl v (S.initial_ongoing (S.linear_initial hv))) (hj.2.2 hx)
  · intro u hx
    exact upper hl (hj.1 hx)
  · intro u hx
    exact upper (fun v hv => hl v (S.initial_ongoing hv)) (hj.2.1 hx)
  · unfold targetScale
    linarith only [mul_le_mul_of_nonneg_left (h.scales hL).2 W.γpos.le]

end
end PaperMath.Bridge
