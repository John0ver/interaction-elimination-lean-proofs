module

public import PaperMath.Common.FeeProfiles

/-! A fixed mathematical workflow. Each lower estimate is derived from
the policy at one value of the independent agent bit. No optimization over
that bit, the policy tapes or the query responses is used in the proof. -/
@[expose] public section
namespace PaperMath.Fees
noncomputable section
open MeasureTheory Observation LinearStageExecution
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}
universe u v t

structure Workflow (ι ρ : Type*) [Fintype ι] (m : ℕ) where
  M : Matrix ρ ι (ZMod 2)
  stage : ι → Fin m
  nonempty : ∀ j, 1 ≤ stageWidth stage j
  large : 16 ≤ Fintype.card ι
  p : ι → ℝ
  noise : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8
  δ : ℝ
  δpos : 0 < δ
  w : ℝ
  wpos : 0 < w
  γ : ℝ
  γpos : 0 < γ

def small : ℝ := 1/2^17
theorem small_pos : 0 < small := by norm_num [small]
theorem large_pos : 0 < D2.feeConstant := by norm_num [D2.feeConstant]

namespace Workflow
variable (W : Workflow ι ρ m)

abbrev phi := workflowPhi W.M W.stage
abbrev psi := workflowG W.M W.stage
abbrev L := Real.log (1/W.δ)
def Matched : Prop := W.γ/2 ≤ W.w * W.L ∧ W.w * W.L ≤ 2 * W.γ
def Regime : Prop := D2.Regime W.M W.stage W.δ

theorem phi_pos : 0 < W.phi :=
  zero_lt_one.trans_le (D2.one_le_workflowPhi W.M W.stage W.nonempty
    (D2.block_count_bounds W.stage W.nonempty (by have := W.large; omega)).1)

theorem psi_pos : 0 < W.psi := W.phi_pos.trans_le (E1Upper.phi_le_workflowG _ _)

/-- A presentation of a policy in the original transcript model at a
fixed independent bit. Integrability and equality give its actual profile.
All price information comes from the workflow. -/
structure Presentation (f : Profile ι) (b : Bool) where
  Agent : Type u
  Expert : Type v
  [agentSpace : MeasurableSpace Agent]
  [expertSpace : MeasurableSpace Expert]
  X : Experiment ι ρ Agent Expert m
  matrix_eq : X.M = W.M
  stage_eq : X.stage = W.stage
  noise_eq : X.p = W.p
  private_bit : X.u = b
  reliable : X.Reliable W.δ
  C : X.Ledger
  integrable : ∀ x, Integrable (C.fee W.w W.γ x) X.μ
  actual : ∀ x, (∫ z, C.fee W.w W.γ x z ∂X.μ) = f x b

attribute [instance] Presentation.agentSpace Presentation.expertSpace

structure LinearPresentation (f : Profile ι) (b : Bool) extends W.Presentation f b where
  index : Type t
  [finite : Fintype index]
  S : Matrix index ι (ZMod 2)
  legal : rowSpace S ≤ rowSpace toPresentation.X.M
  label : toPresentation.X.LabelBits S
  code : Experiment.InitialEncoding toPresentation.C S

variable {W} {f : Profile ι} {b : Bool}

theorem Presentation.budget (P : W.Presentation f b) :
    P.C.Budget W.w W.γ (worst f) :=
  fun x => ⟨P.integrable x,(P.actual x).le.trans (le_worst f x b)⟩

theorem Presentation.lower (P : W.Presentation f b)
    (hp : W.γ/2 ≤ W.w * W.L) (hr : W.Regime) :
    small * W.γ * W.phi ≤ worst f := by
  have hstage : ∀ j, 1 ≤ stageWidth P.X.stage j := by rw [P.stage_eq]; exact W.nonempty
  have hreg : D2.Regime P.X.M P.X.stage W.δ := by rw [P.matrix_eq,P.stage_eq]; exact hr
  have h := P.C.appendix_B4 hstage W.large W.wpos W.γpos P.budget W.δpos hp P.reliable hreg
  rw [P.matrix_eq,P.stage_eq] at h
  unfold small phi
  linarith only [h]

theorem Presentation.bounded_lower (P : W.Presentation f b)
    (hp : W.γ/2 ≤ W.w * W.L) (hb : ∀ j, stageWidth W.stage j ≤ 4)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    small * W.γ * Fintype.card ι ≤ worst f := by
  have h := P.C.appendix_B6_lower (by rw [P.stage_eq]; exact W.nonempty)
    (by rw [P.stage_eq]; exact hb) W.large W.wpos W.γpos P.budget W.δpos hp P.reliable hL
  unfold small
  linarith only [h]

theorem LinearPresentation.lower (P : W.LinearPresentation f b)
    (hp : W.γ/2 ≤ W.w * W.L) (hr : W.Regime) :
    W.γ / 8 * W.psi ≤ worst f := by
  let _ := P.finite
  have h := P.C.appendix_E1_lower P.S P.legal P.label P.code W.large W.wpos W.γpos P.budget
    W.δpos hp (regime_log_bound hr) P.reliable
  rw [P.matrix_eq,P.stage_eq] at h
  exact h

theorem LinearPresentation.common_lower (P : W.LinearPresentation f b)
    (hp : W.γ/2 ≤ W.w * W.L) (hr : W.Regime) :
    small * W.γ * W.psi ≤ worst f := by
  apply le_trans _ (P.lower hp hr)
  apply mul_le_mul_of_nonneg_right _ W.psi_pos.le
  unfold small
  linarith [W.γpos]

variable (W)

abbrev Initial := D2.InitialProcedure W.M W.stage W.δ W.w W.γ
abbrev Linear := E1Upper.FixedLinearProcedure W.M W.stage W.δ W.w W.γ

theorem witnesses (hp : W.Matched) (hr : W.Regime) :
    ∃ (P : W.Initial) (Q : W.Linear),
      (∀ x b, initialProfile P x b ≤ D2.feeConstant * W.γ * W.phi) ∧
      (∀ x b, linearProfile Q x b ≤ D2.feeConstant * W.γ * W.psi) := by
  obtain ⟨P⟩ := (D2.appendix_D2 W.M W.stage W.nonempty W.large W.p W.noise
    W.δpos W.wpos.le W.γpos.le hp hr).2
  obtain ⟨Q⟩ := (E1Upper.appendix_E1_upper W.M W.stage W.nonempty W.large W.p W.noise
    W.δpos W.wpos.le W.γpos.le hp hr).2
  exact ⟨P,Q,fun x _ => P.expected_fee x,fun x _ => Q.expected_fee x⟩

end Workflow

end
end PaperMath.Fees
