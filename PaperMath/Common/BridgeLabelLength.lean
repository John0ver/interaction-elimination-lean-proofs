module

public import PaperMath.Common.BridgeDualConclusion
public import PaperMath.Appendix.E1

/-! E.4. Per-world literal length and conditional length on the original pair of private tapes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment E1Communication LinearLabelCommunication CommunicationAveraging


namespace EqualLabels

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {κ : Type*} {S : Matrix κ ι (ZMod 2)} (C : X.Ledger)
  (D : InitialEncoding C S) {w γ K δ : ℝ}

abbrev tapes := X.privateA.prod X.privateE

def cost (t : A × E) := ∫ v, C.uniformCost (t,v) ∂X.noise

theorem cost_integrable (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    Integrable (cost X C) (tapes X) := by
  have hi : Integrable C.uniformCost ((tapes X).prod X.noise) := C.uniformCost_integrable hw hg hK
  exact hi.integral_prod_left

theorem average_cost (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    (∫ t, cost X C t ∂tapes X) = (∑ x, C.meanPaid x) / Fintype.card (ι → ZMod 2) := by
  have hi : Integrable C.uniformCost ((tapes X).prod X.noise) := C.uniformCost_integrable hw hg hK
  rw [← C.uniformCost_eq hw hg hK]
  exact (integral_prod C.uniformCost hi).symm

theorem literal (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hr : X.Reliable δ) (hlen : ∀ t x u, D.emit t x = some u → u.length = S.rank)
    (x : ι → ZMod 2) :
    (1-δ)*γ*S.rank ≤ γ*C.meanPaid x := by
  have hi := integrable_completion
    (completionIndicator_measurable D.word D.measurable_word x).aestronglyMeasurable
    (Eventually.of_forall (completionIndicator_bounds D.word x)) (μ := X.μ)
  have hn : (∫ z, completionIndicator D.word x z * (S.rank:ℝ) ∂X.μ) ≤ C.meanPaid x := by
    apply integral_mono_ae (hi.mul_const _) (C.paid_integrable hw.le hg hK x)
    filter_upwards [D.charged x] with z hz
    cases he : D.emit z.1 x with
    | none => simp [completionIndicator,InitialEncoding.word,he]
    | some u =>
      have hl := hz u he
      rw [hlen _ _ _ he] at hl
      simpa [completionIndicator,InitialEncoding.word,he] using hl
  rw [integral_mul_const] at hn
  have hh := (mul_le_mul_of_nonneg_right (D.completion_lower hr x)
    (Nat.cast_nonneg S.rank)).trans hn
  linarith only [mul_le_mul_of_nonneg_left hh hg.le]

/-- E.4. Keep exactly the two initial tapes fixed, average the actual
charge over the noise and worlds, and drop premature abandonments only
from the lower estimate. -/
theorem appendix_E4 (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    ∀ᵐ t ∂tapes X,
    let g := completionMass (D.emit t)
    let L := ∑ u : completedWords (D.emit t),
      leafMass (D.emit t) u.val * (u.val.length:ℝ)
    g * S.rank + g * Real.logb 2 g ≤ L ∧ L ≤ cost X C t := by
  have hi : Integrable C.uniformCost ((tapes X).prod X.noise) := C.uniformCost_integrable hw hg hK
  have he : ∀ᵐ z ∂(tapes X).prod X.noise, ∀ x u,
      D.emit z.1 x = some u → u.length ≤ C.paid x z := ae_all_iff.mpr D.charged
  filter_upwards [hi.prod_right_ae,Measure.ae_ae_of_ae_prod he] with t ht ha
  intro g L
  refine ⟨completed_length_lower S (D.emit t) (D.decode t) (D.lossless t)
    (D.prefix_free t),?_⟩
  have hb : (∫ _v, L ∂X.noise) ≤ cost X C t := by
    apply integral_mono_ae (integrable_const _) ht
    filter_upwards [ha] with v hv
    exact completed_length_le_actual (D.emit t) (fun x => C.paid x (t,v)) hv
  simpa using hb

end EqualLabels

end
end PaperMath.Bridge
