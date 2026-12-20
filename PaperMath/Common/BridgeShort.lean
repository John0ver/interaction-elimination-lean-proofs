module

public import PaperMath.Common.BridgeLimited

/-! The sharp deterministic observation cap and the same zero-lesson witness for all three bounded-block upper estimates. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

open BoundedBlock

namespace Majority
variable (W : Workflow ι ρ m)

/-- B.57–B.59 with the smaller path bound in B.58 on the same ledger
used for the actual fee. -/
theorem short_bound (hp : W.Matched) (hb : ∀ j, stageWidth W.stage j ≤ 4)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    let R := (Fintype.card ι:ℝ)
    let P := (lesson W (samples (Fintype.card ι) W.δ)).policy
    let S := classes W
    P.width = 0 ∧ P.Safe ∧ P.Capped (56 * R * W.L) ∧
    P.fees ∈ (Limited.family W (56 * R * W.L)).linear ∧
    small * W.γ * R ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
    S.lin ≤ worst P.fees ∧ worst P.fees ≤ 112 * W.γ * R := by
  let n := samples (Fintype.card ι) W.δ
  let P := (lesson W n).policy
  have hn := (samples_bounds W.large W.δpos hL).2.2
  have hc : P.Capped (56 * (Fintype.card ι:ℝ) * W.L) := by
    intro b x z
    apply (cap W n b x z).trans
    exact (mul_le_mul_of_nonneg_left (hn.1.trans hn.2)
      (Nat.cast_nonneg _)).trans_eq (by unfold Workflow.L; ring)
  obtain ⟨hs,hf,hu⟩ := witness W hp.2 hL
  obtain ⟨h₁,h₂,h₃,_⟩ := bounded W hp hb hL
  have hd (f) (h : f ∈ (classes W).linear) : small * W.γ * Fintype.card ι ≤ worst f :=
    ((presented W).ongoing f ((classes W).initial_ongoing
      ((classes W).linear_initial h))).some.bounded_lower hp.1 hb hL
  exact ⟨rfl,hs,hc,Limited.linear P hs (empty W n) hc,h₁,h₂,h₃,
    Fees.upper hd hf,(worst_le _).mpr hu⟩

end Majority

end
end PaperMath.Bridge
