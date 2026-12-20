module

public import PaperMath.Common.BridgeLimited
public import PaperMath.Common.BridgeCorrection

/-! For a fixed initial matrix, transfer an output and count distribution together with its cap to the actual protocol on every tape. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript.Protocol Fees
variable {ι ρ : Type*} {κ : Type} [Fintype ι]

namespace Single
variable [Fintype κ] (W : Workflow ι ρ 1) (S : Matrix κ ι (ZMod 2))
  (P : (κ → ZMod 2) → Program ι (ι → ZMod 2)) {v : ℝ}

theorem capped (d : (ρ → ZMod 2) → (κ → ZMod 2))
    (hc : ∀ t, (P t).Cap v) : (strategy W d P).Capped v := by
  apply Strategy.Uniform.actual
  intro b t
  rw [← add_zero v]
  apply Program.budget _ _ _ (hc t)
  intro z i
  exact le_rfl

theorem bounded (hc : ∀ t, (P t).Cap v) (hS : rowSpace S ≤ rowSpace W.M)
    (hr : ∀ x, (P (S.mulVec x)).eval W.p (observedBits x) (wrong x) ≤ W.δ) :
    price W S P ∈ (Limited.family W v).linear := by
  obtain ⟨d,hd⟩ := factor W S hS
  let Q := strategy W d P
  have h : Q.Safe := by
    intro b x
    rw [show Q = strategy W d P from rfl,eval,hd]
    convert hr x using 2
    funext z n
    by_cases hz : z = x <;> simp [Strategy.failure,wrong,hz]
  let L : Q.Linear := {
    index := κ
    S := S
    legal := hS
    only := fun x y he => (hd x).trans (he.trans (hd y).symm)
    read := id
    values := hd }
  have heq : Q.fees = price W S P := by
    funext x b
    rw [avg_fee,show Q = strategy W d P from rfl,eval,hd]
    rfl
  exact heq ▸ Limited.linear Q h L (capped W P d hc)

/-- A response law can use a different finite sample space for each label.
Realize its exact profile in the pathwise bounded family. -/
theorem realize (E : (κ → ZMod 2) → Correction.Test ι)
    (hS : rowSpace S ≤ rowSpace W.M) (hv : 0 ≤ v)
    (hg : ∀ t x, (P t).Gives W.p (observedBits x) ((E t).law x) (E t).output (E t).calls)
    (hc : ∀ t u, ((E t).calls u:ℝ) ≤ v)
    (hr : ∀ x, (E (S.mulVec x)).error x ≤ W.δ) :
    (fun x _ => W.γ * Fintype.card κ + W.w *
      (∑ u, (E (S.mulVec x)).law x u * ((E (S.mulVec x)).calls u:ℝ))) ∈
      (Limited.family W v).linear := by
  let Q t := (P t).limited 0 ⌊v⌋₊
  have ht t x : (Q t).Gives W.p (observedBits x) ((E t).law x) (E t).output (E t).calls :=
    (hg t x).limited 0 (fun u => Nat.le_floor (hc t u))
  have h (x : ι → ZMod 2) :
      (Q (S.mulVec x)).eval W.p (observedBits x) (wrong x) ≤ W.δ := by
    rw [ht]
    have hx := hr x
    unfold Correction.Test.error at hx
    refine le_trans ?_ hx
    apply Finset.sum_le_sum
    intro u _
    by_cases he : (E (S.mulVec x)).output u = x <;> simp [wrong,he]
  convert bounded W S Q (fun t => (P t).cap_floor 0 hv) hS h using 1
  funext x b
  rw [price,ht]
  rfl

end Single

end
end PaperMath.Bridge
