module

public import PaperMath.Common.AdviceGrowth

/-! Proposition H.3 including its consequence for near-minimizers.
The threshold depends only on D. The lower bound on the product
holds even for a partial record if the same fee hypothesis holds. -/
@[expose] public section
namespace PaperMath.Acquisition
noncomputable section
open Fees Filter Topology
open scoped Classical

variable {R : ℕ} {ρ : Type*} (W : Workflow (Fin R) ρ 1)
    {D : ℝ} {S : Classes (Fin R)}

theorem near_fee (hf : 0 < F R)
    (hne : S.ongoing.Nonempty) (hk : S.ad ≤ D * W.γ * F R) :
    ∃ f ∈ S.ongoing, worst f ≤ (D+1) * W.γ * F R := by
  by_contra! h
  have he : (D+1)*W.γ*F R ≤ S.ad := Fees.lower hne (fun f hf => (h f hf).le)
  linarith only [he,hk,mul_pos W.γpos hf]

theorem product_of_protocol (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w * W.L)
    (hs : Thin R D) {f : Profile (Fin R)} {b : Bool}
    (Z : W.Presentation f b) (hk : worst f ≤ D * W.γ * F R) :
    R * Real.log R ≤ 256 * Real.log 7 * D * (W.L * F R) ∧
    T R ≤ 512 * Real.log 7 * D * W.L := by
  have hr : 16 ≤ R := by simpa using W.large
  obtain ⟨hb,hn⟩ := Z.matched_average hp hk
  have ht := (Z.advice he).1
  rw [Fintype.card_fin] at ht
  exact ⟨force_product hr hs Z.C.uniformPaid_nonneg hb hn ht,
    force_scale hr hs Z.C.uniformPaid_nonneg hb hn ht⟩

theorem product_of_infimum (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w * W.L)
    (hs : Thin R (D+1)) (ht : W.Presented S) (hne : S.ongoing.Nonempty)
    (hk : S.ad ≤ D * W.γ * F R) :
    R * Real.log R ≤ 256 * Real.log 7 * (D+1) * (W.L * F R) ∧
    T R ≤ 512 * Real.log 7 * (D+1) * W.L := by
  have hr : 16 ≤ R := by simpa using W.large
  obtain ⟨f,hf,hk'⟩ := near_fee W (F_pos (by omega)) hne hk
  obtain ⟨Z⟩ := ht.ongoing f hf
  exact product_of_protocol W he hp hs Z hk'

theorem proposition_H3 (D : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ W : Workflow (Fin R) ρ 1, ∀ S : Classes (Fin R),
      W.δ ≤ 1/8 → W.γ/2 ≤ W.w * W.L → W.Presented S → S.ongoing.Nonempty →
      S.ad ≤ D * W.γ * F R →
      R * Real.log R ≤ 256 * Real.log 7 * (D+1) * (W.L * F R) ∧
      T R ≤ 512 * Real.log 7 * (D+1) * W.L := by
  filter_upwards [thin_eventually (D+1)] with R hs
  intro W S he hp ht hne hk
  exact product_of_infimum W he hp hs ht hne hk

end
end PaperMath.Acquisition
