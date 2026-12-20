module

public import PaperMath.Common.BridgeNullityCounts

/-! B.60–B.61. The actual confidence and price premises give a count bound and the sharper two-price fee estimate. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Observation
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Nullity

variable (W : Workflow ι ρ m)

theorem lower {f : Profile ι} (P : Model W f)
    (hL : nullityConfidence W.M W.stage W.δ) (hw : W.γ/2 ≤ W.w*W.L) :
    W.γ * W.phi / 2^14 ≤ worst f := by
  have hs : ∀ j, 1 ≤ stageWidth (P.X false).stage j := by
    rw [P.stage]; exact W.nonempty
  have hl : nullityConfidence (P.X false).M (P.X false).stage W.δ := by
    rw [P.stage,P.matrix]; exact hL
  have h := (P.C false).appendix_B7 hs W.large W.wpos W.γpos (P.view false).budget
    W.δpos hw (P.reliable false) hl
  rw [P.matrix,P.stage] at h
  exact h

theorem witness (hL : nullityConfidence W.M W.stage W.δ)
    (hp : proposal W / W.phi ≤ W.L) :
    ∃ (f : Profile ι) (P : Model W f), P.initial ∧ P.Limited (allowance W) ∧
      (∀ x b, (P.C b).meanPaid x ≤ 10 * W.phi ∧
        (∑ i, (P.C b).meanQueries x i) ≤ 2^36 * W.L * W.phi) ∧
      worst f ≤ (10*W.γ + 2^36 * W.w * W.L) * W.phi := by
  have hl := (nullity_sufficient hL).1
  obtain ⟨f,P,hi,hc,h⟩ := initial_counts W hl
  have hh (x b) := And.intro (h x b).1 ((h x b).2.trans (query_estimate W hl hp))
  refine ⟨f,P,hi,hc,hh,(worst_le f).mpr fun x b => ?_⟩
  rw [(P.view b).fee_eq x]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hh x b).1 W.γpos.le)
    (mul_le_mul_of_nonneg_left (hh x b).2 W.wpos.le))
  exact le_of_eq (by ring)

theorem comparison (hL : nullityConfidence W.M W.stage W.δ)
    (hw : W.γ/2 ≤ W.w*W.L) (hp : proposal W / W.phi ≤ W.L) :
    W.γ * W.phi / 2^14 ≤ (classes W).ad ∧
    (classes W).ad ≤ (classes W).pre ∧
    (classes W).pre ≤ (Limited.policies W).pre ∧
    (Limited.policies W).pre ≤ (10*W.γ + 2^36 * W.w * W.L) * W.phi := by
  obtain ⟨f,P,hi,hc,_,hu⟩ := witness W hL hp
  have hb : ∀ g ∈ (classes W).ongoing, W.γ * W.phi / 2^14 ≤ worst g :=
    fun _ h => lower W h.some hL hw
  have hi' : f ∈ (classes W).initial := ⟨P,hi⟩
  have hc' : f ∈ (Limited.policies W).initial := ⟨P,hc,hi⟩
  have hl := fun g (h : g ∈ (classes W).initial) => hb g ((classes W).initial_ongoing h)
  have ht := (Limited.forget W (allowance W)).2.1
  exact ⟨Fees.lower ⟨f,⟨P⟩⟩ hb,inclusion hb ⟨_,hi'⟩ (classes W).initial_ongoing,
    inclusion hl ⟨_,hc'⟩ ht,(Fees.upper (fun g h => hl g (ht h)) hc').trans hu⟩

end Nullity

end
end PaperMath.Bridge
