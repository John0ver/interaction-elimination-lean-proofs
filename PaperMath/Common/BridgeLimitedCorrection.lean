module

public import PaperMath.Common.BridgeLimitedSingle
public import PaperMath.Common.BridgeGraphCorrection

/-! Exact correction and graph lesson profiles in the pathwise bounded original protocol class. The label is fixed before the observation process. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees
variable {ι ρ : Type*} [Fintype ι]

namespace Limited
open Correction

theorem correction (W : Workflow ι ρ 1) (L : Correction.Lesson ι W.p W.δ)
    (hs : rowSpace L.H ≤ rowSpace W.M) (hr : L.Reliable) {v : ℝ} (hv : 0 ≤ v)
    (hc : L.Capped v) :
    (fun x _ => L.fee W.w W.γ x) ∈ (family W v).linear := by
  choose P hP using fun s => realize_test (L.realized s)
  have h := Single.realize W L.H P L.test hs hv hP hc hr
  rw [Fintype.card_fin] at h
  exact h

open Graph
variable {r n g : ℕ} {W : Workflow (Fin r) (Fin n) 1}

theorem graph (A : GraphLesson W g) (he : W.δ ≤ 1/8)
    (hr : A.act.Reliable) (hc : A.act.Capped) :
    A.profile ∈ (family W (hardCap r W.L)).linear := by
  choose P hP using fun s => realize_graph (A.act.realized s)
  have hl : 16 ≤ r := by simpa using W.large
  have hv := hardCap_nonneg hl (Acquisition.log_eight W.δpos he)
  have h := Single.realize W A.sketch.H P A.act.test A.sketch.legal hv hP hc hr
  rw [Fintype.card_fin] at h
  exact h

theorem graph_upper (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    ∃ A : GraphLesson W g, A.profile ∈ (family W (hardCap r W.L)).linear ∧
      (A.sketch.H.rank:ℝ) ≤ 8 * (mass W.M + JIsolation.acquisition r W.L) ∧
      worst A.profile ≤ 2^50 * targetScale W := by
  obtain ⟨A,hr,hc,hb,hf⟩ := upper_L46 h he hp
  exact ⟨A,graph A he hr hc,hb,hf⟩

end Limited

end
end PaperMath.Bridge
