module

public import PaperMath.Common.BridgeLimitedMain
public import PaperMath.Common.BridgePrescribed
public import PaperMath.Common.BridgeCorrection
public import PaperMath.Common.ObservationLogBound

/-! N.2 and the observation bound in the table. A single bound expressed in R and L for both branches and for all prescribed check families. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Limited

theorem mono (W : Workflow ι ρ m) {u v : ℝ} (h : u ≤ v) :
    (family W u).initial ⊆ (family W v).initial ∧
    (family W u).linear ⊆ (family W v).linear := by
  have hu {f : Profile ι} (P : Model W f) (hp : P.Limited u) : P.Limited v := by
    intro b x z
    obtain ⟨H,hH,hn⟩ := hp b x z
    exact ⟨H,hH,hn.trans h⟩
  constructor <;> rintro f ⟨P,hp,hq⟩ <;> exact ⟨P,hu P hp,hq⟩

def product (W : Workflow ι ρ m) :=
  family W (Correction.hardCap (Fintype.card ι) W.L)

theorem product_bound (W : Workflow ι ρ m) (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    allowance W ≤ Correction.hardCap (Fintype.card ι) W.L := by
  have he : W.δ ≤ 1/8 :=
    (Observation.small_risk W.δpos (Observation.log_seventeen_le W.large hl)).trans (by norm_num)
  have h := Correction.hardCap_nonneg W.large (Acquisition.log_eight W.δpos he)
  apply (C2.rate_product W.large hl).trans
  unfold Correction.hardCap at h ⊢
  linarith only [h]

theorem bounded_main (W : Workflow ι ρ m) (hp : W.Matched) (hr : W.Regime) :
    (∃ f ∈ (product W).initial, worst f ≤ D2.feeConstant * W.γ * W.phi) ∧
    (∃ g ∈ (product W).linear, worst g ≤ D2.feeConstant * W.γ * W.psi) := by
  obtain ⟨⟨f,hf,fb⟩,⟨g,hg,gb⟩⟩ := witnesses W hp hr
  obtain ⟨hi,hl⟩ := mono W (product_bound W (Observation.regime_log_bound hr))
  exact ⟨⟨f,hi hf,(worst_le f).mpr fb⟩,⟨g,hl hg,(worst_le g).mpr gb⟩⟩

end Limited

open LinearStageExecution

theorem Taught.product {W : Workflow ι ρ m} {V : Spaces W.stage}
    {D : LinearStageLessons.Data W.M W.stage V} {P : Strategy W (Rows W V → ZMod 2)}
    (h : Taught W D P) (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    P.fees ∈ (Limited.product W).linear := by
  let L : P.Linear := {
    index := Rows W V
    S := D.matrix
    legal := D.matrix_legal
    only := fun x y he => (h.2.2.2.1 x).trans (he.trans (h.2.2.2.1 y).symm)
    read := id
    values := h.2.2.2.1 }
  exact (Limited.mono W (Limited.product_bound W hl)).2
    (Limited.linear P h.1 L h.capped)

end
end PaperMath.Bridge
