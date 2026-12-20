module

public import PaperMath.Common.InitialCaps
public import PaperMath.Common.ObservationLogBound
public import PaperMath.Common.FixedParameters

/-! The mathematical part of Proposition N.2 (physical pages 96–97).
Both finite constructions and their worst-case risk and fee guarantees
are accompanied by a deterministic inequality for actual observations. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open LinearStageExecution Observation
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

def pathBound : ℝ := (2:ℝ)^35 * Fintype.card ι * W.L *
  Real.log (Fintype.card ι * W.L) * Real.log (Fintype.card ι)

theorem appendix_N2 (hp : W.Matched) (hr : W.Regime) :
    ∃ (P : W.Initial) (Q : W.Linear),
    worst (initialProfile P) ≤ D2.feeConstant * W.γ * W.phi ∧
    worst (linearProfile Q) ≤ D2.feeConstant * W.γ * W.psi ∧
    (∀ label s, (P.calls label s:ℝ) ≤ W.pathBound) ∧
    (∀ label s, (Q.calls label s:ℝ) ≤ W.pathBound) := by
  have hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L := regime_log_bound hr
  have h0 := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hl
  have hP := W.regime_proposal hr
  have hG : W.proposal ≤ 16 * W.L * W.psi :=
    hP.trans (mul_le_mul_of_nonneg_left W.phi_le_psi (mul_nonneg (by norm_num) h0))
  obtain ⟨P,hp'⟩ := D2.with_cap W.M W.stage W.nonempty W.large W.p W.noise W.δpos
    W.wpos.le W.γpos.le hp.2 hl hP
  obtain ⟨Q,hq'⟩ := E1Upper.with_cap W.M W.stage W.nonempty W.large W.p W.noise W.δpos
    W.wpos.le W.γpos.le hp.2 hl hG
  have hb := C2.rate_product W.large hl
  exact ⟨P,Q,(worst_le _).mpr fun x _ => P.expected_fee x,
    (worst_le _).mpr fun x _ => Q.expected_fee x,
    fun l z => (hp' l z).trans hb,fun l z => (hq' l z).trans hb⟩

end
end PaperMath.Fees.Workflow
