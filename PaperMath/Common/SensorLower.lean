module

public import PaperMath.Common.SensorPosterior
public import PaperMath.Common.SensorBounded
public import PaperMath.Common.SensorLinear

/-! The two confidence regimes and the two access models use the same coordinate accounting. The loss s is no larger than the simulation overhead Dₛ. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}

section
namespace Experiment.Ledger

variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ I A E m} (C : X.Ledger) {w γ K δ : ℝ}

theorem appendix_B4 (hr : ∀ j, 1 ≤ stageWidth X.stage j) (hR : 16 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (hd : 0 < δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hregime : D2.Regime X.M X.stage δ) :
    γ * workflowPhi X.M X.stage ≤ 2^17 * K := by
  rcases hregime with ⟨hb,hL⟩ | ⟨hL,hΦ⟩
  · have h := C.appendix_B6_lower hr hb hR hw hg hK hd hprice hrisk hL
    linarith only [h,mul_le_mul_of_nonneg_left (workflowPhi_le_card X.M X.stage) hg.le]
  · have h := C.appendix_B3 hr hR hw hg hK hd hprice hrisk (max_le_iff.mp hL).1 hΦ
    have hp := (Nat.cast_nonneg m (α := ℝ)).trans (blocks_le_phi X.M X.stage hr)
    linarith only [h,mul_nonneg hg.le hp]
end Experiment.Ledger
end

open Fees LocalParity

namespace Experiment.Ledger
variable [MeasurableSpace A] [MeasurableSpace E] {X : Experiment ι ρ I A E m}
  (C : X.Ledger) {W : Workflow ι ρ m} {s : ℕ} {K : ℝ}

theorem ongoing_lower (hM : X.M = W.M) (hst : X.stage = W.stage)
    (hp : W.γ/2 ≤ W.w * W.L) (hr : W.Regime) (hrisk : X.Reliable W.δ)
    (hbudget : C.Budget W.w W.γ K) :
    small * W.γ * W.phi ≤ K := by
  have h := C.appendix_B4 (by rw [hst]; exact W.nonempty) W.large W.wpos W.γpos
    hbudget W.δpos hp hrisk (by rw [hM,hst]; exact hr)
  rw [hM,hst] at h
  unfold small Workflow.phi
  linarith only [h]

theorem linear_lower [Fintype κ] (hM : X.M = W.M) (hst : X.stage = W.stage)
    (hp : W.γ/2 ≤ W.w * W.L) (hr : W.Regime) (hrisk : X.Reliable W.δ)
    (hbudget : C.Budget W.w W.γ K) (S : Matrix κ ι (ZMod 2))
    (hS : rowSpace S ≤ rowSpace W.M) (hl : X.LabelBits S) (D : InitialEncoding C S) :
    small * W.γ * W.psi ≤ K := by
  have h := C.appendix_E1_lower S (hM.symm ▸ hS) hl D W.large W.wpos W.γpos hbudget
    W.δpos hp (regime_log_bound hr) hrisk
  rw [hM,hst] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ W.psi_pos.le) h
  unfold small
  linarith only [W.γpos]

end Experiment.Ledger

theorem arity_le_overhead {s : ℕ} (hs : 1 ≤ s) : (s:ℝ) ≤ overhead s := by
  refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg s) ?_) (overhead_bounds hs).2
  exact_mod_cast (show 1 ≤ trials s from BoundedBlock.repetitions_pos _)

end
end PaperMath.Sensors
