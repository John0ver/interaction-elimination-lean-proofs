module

public import PaperMath.Common.SensorMain
public import PaperMath.Common.BridgeEvidenceProfiles

/-! N.4 and N.1. All three optima can only decrease when the primitive menu is enlarged. Specialize (N.10) to any public evidence basis. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open LocalParity MeasureTheory Transcript Transcript.Protocol Fees
variable {ι ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m}

theorem inclusion_all (U : Menu W s) (hs : 1 ≤ s) :
    (Bridge.classes W).ongoing ⊆ (classes U).ongoing := by
  rintro f ⟨P⟩
  exact ⟨Primitive.extend U P hs⟩

theorem fees_nonneg (U : Menu W s) (f : Profile ι) (hf : f ∈ (classes U).ongoing) :
    0 ≤ worst f := by
  obtain ⟨P⟩ := hf
  apply le_trans _ (le_worst f 0 false)
  rw [← P.actual]
  apply integral_nonneg
  intro z
  have := W.γpos
  have := W.wpos
  unfold Experiment.Ledger.bill
  positivity

theorem menu_le (U : Menu W s) (hs : 1 ≤ s) (hp : W.Matched) (hr : W.Regime) :
    (classes U).ad ≤ (Bridge.classes W).ad ∧
    (classes U).pre ≤ (Bridge.classes W).pre ∧
    (classes U).lin ≤ (Bridge.classes W).lin := by
  obtain ⟨⟨f,hf,_⟩,⟨g,hg,_⟩⟩ := Bridge.witnesses W hp hr
  exact ⟨inclusion (fees_nonneg U) ⟨f,(Bridge.classes W).initial_ongoing hf⟩ (inclusion_all U hs),
    inclusion (fun h hh => fees_nonneg U h ((classes U).initial_ongoing hh))
      ⟨f,hf⟩ (Primitive.initial U hs),
    inclusion (fun h hh => fees_nonneg U h ((classes U).initial_ongoing
      ((classes U).linear_initial hh))) ⟨g,hg⟩ (Primitive.linear U hs)⟩

open Bridge.Coordinates Evidence

variable (W : Workflow ι ρ m) (T : Basis W.stage) (U : Menu (standard W T) s)

/-- The three primitive optima refer to the original raw task.
All geometric quantities on the two sides of (N.10) use A T⁻¹. -/
theorem evidence_N10 (hs : 1 ≤ s) (hp : W.Matched) (hr : (standard W T).Regime) :
    let V := standard W T
    let S := classes U
    let B := raw W T
    (S.ad ≤ B.ad ∧ S.pre ≤ B.pre ∧ S.lin ≤ B.lin) ∧
    (small * W.γ / overhead s * V.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧
      S.pre ≤ D2.feeConstant * W.γ * V.phi) ∧
    (small * W.γ / overhead s * V.psi ≤ S.lin ∧
      S.lin ≤ D2.feeConstant * W.γ * V.psi) ∧ S.pre ≤ S.lin := by
  refine ⟨?_,appendix_N1 U hs hp hr⟩
  obtain ⟨h₁,h₂,h₃⟩ := Bridge.Coordinates.optimum W T
  rw [h₁,h₂,h₃]
  exact menu_le U hs hp hr

end
end PaperMath.Sensors.Coupling
