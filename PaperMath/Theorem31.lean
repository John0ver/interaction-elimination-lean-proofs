module

public import PaperMath.Common.FeeWorkflow

/-! Theorem 3.1, mathematical comparison. The first statement works
directly with individual protocols and finite lessons. The second transfers
the resulting inequalities to infima over classes of fee profiles. The
presentation and membership premises are explicit in that transfer. -/
@[expose] public section
namespace PaperMath.Fees
noncomputable section
open MeasureTheory Observation LinearStageExecution
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Workflow
universe a e t
variable (W : Workflow ι ρ m)

/-- (3.1)–(3.2) before taking the infima. Both prices, the stage
partition, the record and every noise coordinate are fixed together. -/
theorem protocol_comparison (hp : W.Matched) (hr : W.Regime) :
    0 < small ∧ 0 < D2.feeConstant ∧
    (∀ (f : Profile ι) (b : Bool), W.Presentation f b →
      small * W.γ * W.phi ≤ worst f) ∧
    (∀ (f : Profile ι) (b : Bool), W.LinearPresentation f b →
      small * W.γ * W.psi ≤ worst f) ∧
    ∃ (P : W.Initial) (Q : W.Linear),
      worst (initialProfile P) ≤ D2.feeConstant * W.γ * W.phi ∧
      worst (linearProfile Q) ≤ D2.feeConstant * W.γ * W.psi := by
  obtain ⟨P,Q,hp',hq'⟩ := W.witnesses hp hr
  exact ⟨small_pos,large_pos,fun _ _ C => C.lower hp.1 hr,fun _ _ C => C.common_lower hp.1 hr,
    P,Q,(worst_le _).mpr hp',(worst_le _).mpr hq'⟩

/-- A semantics for a particular class of protocols. Coverage by
transcripts is required on the lower-bound side only. -/
structure Presented (S : Classes ι) : Prop where
  ongoing : ∀ f ∈ S.ongoing, Nonempty (Presentation.{a,e} W f false)
  linear : ∀ f ∈ S.linear, Nonempty (LinearPresentation.{t,_,_,a,e} W f false)

theorem infima_comparison (hp : W.Matched) (hr : W.Regime)
    (S : Classes ι) (ht : W.Presented S) (P : W.Initial) (Q : W.Linear)
    (hin : initialProfile P ∈ S.initial) (hlin : linearProfile Q ∈ S.linear) :
    (small * W.γ * W.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧
      S.pre ≤ D2.feeConstant * W.γ * W.phi) ∧
    (small * W.γ * W.psi ≤ S.lin ∧ S.lin ≤ D2.feeConstant * W.γ * W.psi) ∧
    S.pre ≤ S.lin := by
  apply S.compare _ _ hin hlin (fun x _ => P.expected_fee x) (fun x _ => Q.expected_fee x)
  · intro f hf
    obtain ⟨T⟩ := ht.ongoing f hf
    exact T.lower hp.1 hr
  · intro f hf
    obtain ⟨T⟩ := ht.linear f hf
    exact T.common_lower hp.1 hr

theorem bounded_infima (hp : W.Matched) (hb : ∀ j, stageWidth W.stage j ≤ 4)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (S : Classes ι) (ht : W.Presented S) (hq : majorityProfile W.stage W.p W.δ W.w ∈ S.linear) :
    small * W.γ * Fintype.card ι ≤ S.ad ∧ S.ad ≤ S.pre ∧
    S.pre ≤ S.lin ∧ S.lin ≤ 112 * W.γ * Fintype.card ι := by
  let Q := majorityProfile W.stage W.p W.δ W.w
  have hl (f) (hf : f ∈ S.ongoing) : small * W.γ * Fintype.card ι ≤ worst f := by
    obtain ⟨T⟩ := ht.ongoing f hf
    exact T.bounded_lower hp.1 hb hL
  have hu := majority_worst W.stage W.p W.noise W.large W.δpos hL W.wpos hp.2
  have hq' := S.linear_initial hq
  obtain ⟨ha,hb'⟩ := S.equation_22 hl ⟨Q,hq⟩
  exact ⟨lower ⟨Q,S.initial_ongoing hq'⟩ hl,ha,hb',
    (upper (fun f hf => hl f (S.initial_ongoing (S.linear_initial hf))) hq).trans hu⟩

end Workflow

end
end PaperMath.Fees
