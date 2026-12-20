module

public import PaperMath.Common.BridgeGraphCharge

/-! L.16. The sharp residual constant at the infimum. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph
variable {n r g : ℕ} {γ : ℝ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

/-- The two inequalities of L.16 hold for the actual ongoing infimum,
with the same linear upper witness as in L.15. -/
theorem equation_L16 (h : HighGirth D g) (hγ : 0 < γ) :
    let W := single D h.large hγ
    let S := classes W
    γ * Real.log 2 / (40 * Real.log 7) * unitCost r ≤
      W.w * W.L / (2 * Real.log 7) * Graph.mass D ∧
    W.w * W.L / (2 * Real.log 7) * Graph.mass D ≤ S.ad ∧
    S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ upperCoeff * γ * unitCost r := by
  let W := single D h.large hγ
  let S := classes W
  obtain ⟨_,_,_,Q,_,_,hQ,_,_,hf,hu⟩ := equation_L15 h hγ
  have he : W.w * W.L = γ * Real.log 2 := by
    change γ * Graph.price r * L r = _
    rw [mul_assoc,price_eq h.pos]
  have hl (f) (hf : f ∈ S.ongoing) := h.lower hγ f false ((presented W).ongoing f hf).some
  have hm := S.initial_ongoing (S.linear_initial hQ.member)
  dsimp only
  rw [he]
  exact ⟨(hl _ hm).1,infimum_bounds S (fun f h' => (hl f h').2) hQ.member (hf.trans hu)⟩

end
end PaperMath.Bridge
