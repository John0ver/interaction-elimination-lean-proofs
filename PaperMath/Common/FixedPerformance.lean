module

public import PaperMath.Common.FixedParameters
public import PaperMath.Common.CappedLinearPlan

/-! A common statement for F.1 and Proposition 4.5. The same matrix
controls the encoder and the cells, and the same record law is used
in the failure, observation-count and expected-fee conclusions. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open FixedLesson LinearStageExecution Observation
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)
local instance stateEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

abbrev Scheme (V : Spaces W.stage) := Plan W.M W.stage W.δ V

def schemeProfile {V : Spaces W.stage} (P : W.Scheme V) : Profile ι :=
  fun x _ => P.meanFee W.w W.γ x

structure Performance {V : Spaces W.stage} (P : W.Scheme V) (T : ℝ) : Prop where
  independent : LinearIndependent (ZMod 2) P.lesson.matrix.row
  legal : rowSpace P.lesson.matrix ≤ rowSpace W.M
  labels : ∀ x, P.lesson.recordMap (W.M.mulVec x) = P.lesson.matrix.mulVec x
  rank : P.lesson.matrix.rank = ∑ j, Module.finrank (ZMod 2) (V j)
  cap : P.Capped
  risk : ∀ x, (∑ z, P.recordLaw (P.encode (W.M.mulVec x)) x z *
    if P.recordFailure (P.encode (W.M.mulVec x)) z then 1 else 0) ≤ W.δ
  fee : ∀ x, P.meanFee W.w W.γ x ≤ constant * W.γ * T

theorem build_lesson {T : ℝ} (ht : 1 ≤ T) (hp : W.Access T)
    (V : Spaces W.stage) (hv : ∀ j, V j ≤ space W.M W.stage j)
    (hc : (∑ j, linearObjective (V j)) ≤ 4*T) :
    ∃ P : W.Scheme V, W.Performance P T := by
  have hr : 1 ≤ Fintype.card ι := by have := W.large; omega
  obtain ⟨hm,hmr⟩ := D2.block_count_bounds W.stage W.nonempty hr
  obtain ⟨P,hcap⟩ := capped_plan W.M W.stage V hv W.nonempty W.large hm hmr W.p W.noise
    W.δpos hp.1
  exact ⟨P,P.lesson.matrix_independent,P.lesson.matrix_legal,P.lesson.record_factorization,
    P.lesson.matrix_rank,hcap,P.record_risk hm,
    scheme_upper P hr W.wpos.le W.γpos.le hp.2.1.2 ht hc hp.2.2⟩

theorem Performance.worst_le {V : Spaces W.stage} {P : W.Scheme V} {T : ℝ}
    (h : W.Performance P T) :
    worst (W.schemeProfile P) ≤ constant * W.γ * T :=
  (Fees.worst_le _).mpr fun x _ => h.fee x

theorem access_linear_lower {T : ℝ} (hp : W.Access T)
    (f : Profile ι) (b : Bool) (D : W.LinearPresentation f b) :
    W.γ / 8 * W.psi ≤ worst f := by
  let _ := D.finite
  have h := D.C.appendix_E1_lower D.S D.legal D.label D.code W.large W.wpos W.γpos
    D.budget W.δpos hp.2.1.1 hp.1 D.reliable
  rw [D.matrix_eq,D.stage_eq] at h
  exact h

end
end PaperMath.Fees.Workflow
