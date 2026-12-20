module

public import PaperMath.Common.BridgeLimitedCorrection

/-! L.34. The exact cost for any fixed legal accurate sketch, at arbitrary positive prices. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph
variable {n r b g : ℕ} {W : Workflow (Fin r) (Fin n) 1}

/-- No price matching is needed for L.34. The given H determines the
policy, and all three terms are charged on its original observation law. -/
theorem equation_L34 (h : HighGirth W.M g) (he : W.δ ≤ 1/8)
    {H : Mat b r} (hi : LinearIndependent (ZMod 2) H.row)
    (hl : rowSpace H ≤ rowSpace W.M) (hs : Distance H g) (ha : Accurate H W.p W.δ) :
    ∃ A : Policy H W.p g W.δ, A.Reliable ∧ A.Capped ∧
      (fun x _ => A.fee W.w W.γ x) ∈ (Limited.family W (Correction.hardCap r W.L)).linear ∧
      ∀ x, A.fee W.w W.γ x ≤ W.γ * H.rank + W.w * graphCharge r g W.L := by
  have hb := hi.rank_matrix.trans (Fintype.card_fin _)
  obtain ⟨A,hA,hc,hf⟩ := appendix_L6 h.large h.gpos hb hs W.noise ha W.δpos he W.wpos.le W.γ
  refine ⟨A,hA,hc,?_,hf⟩
  choose P hP using fun s => realize_graph (A.realized s)
  have hv := Correction.hardCap_nonneg h.large (Acquisition.log_eight W.δpos he)
  have ht := Single.realize W H P A.test hl hv hP hc hA
  rw [Fintype.card_fin] at ht
  exact ht

end
end PaperMath.Bridge
