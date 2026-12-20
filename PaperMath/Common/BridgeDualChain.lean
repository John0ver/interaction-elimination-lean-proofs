module

public import PaperMath.Common.BridgeDualLikelihood
public import PaperMath.Common.BridgeDualFailure

/-! B.37. Simultaneous stopping, projection and density, likelihood comparison and the actual number of changed-coordinate responses. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

variable [Subsingleton E] (e : E) (j : Fin m) (s : List SignatureEvent)
  (C : X.Ledger) {ε : ℝ}

abbrev affected :=
  currentDifference (fun i => (X.stage i).val) j.val (observedBits x) (observedBits y)

/-- The chain in B.37 for the stopped law. The equalities are exact
because calls on this block cannot occur later on a successful path. -/
theorem appendix_B37 (hr : X.Reliable ε) (hq : 0 < X.q x s)
    (hprev : ∀ i, (X.stage i).val < j.val → x i = y i)
    (hdiff : ∃ i, (X.stage i).val = j.val ∧ x i ≠ y i)
    (hy : X.replay e j x s (X.M.mulVec y)) :
    ∃ f : Card A ι → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ g : Card A ι → ℝ, (∫ r, f r * g r ∂stopLaw X x y e j x) =
        ∫ r, g r ∂projected X x y e j s) ∧
      X.μ.real (X.G y (m-1))ᶜ ≤ ε ∧
      (∫ r, f r ∂stopLaw X x y e j y) ≤ X.μ.real (X.G y (m-1))ᶜ ∧
      (∫ z in X.signed x (m-1) s,
        attenuation (affected X x y j) (record X x y e j x z) ∂X.μ) ≤
        (∫ r, f r ∂stopLaw X x y e j y) ∧
      (∫ z in X.signed x (m-1) s,
        attenuation (affected X x y j) (record X x y e j x z) ∂X.μ) =
        ∫ z in X.signed x (m-1) s,
          (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter
            (fun i => (X.stage i).val = j.val ∧ x i ≠ y i), C.queries x z i) ∂X.μ := by
  obtain ⟨π,hd,hj,hs⟩ := common X x y e j s hq hy
  obtain ⟨f,hf,hb,hz,he⟩ := Dual.density X x y e j π s hj hs hd
  have hp := earlier_answers X.stage X.u x y j.val hprev
  obtain ⟨i,hi,hn⟩ := hdiff
  have ha : X.answer x j.val ≠ X.answer y j.val :=
    fun h => hn ((blockAnswer_eq_iff X.stage X.u x y j.val).mp h i hi)
  obtain ⟨hc,hD⟩ := X.P.local_difference _ X.localQueries j.val (observedBits x) (observedBits y)
    (fun k hk => (observedBits_eq_iff x y k).mpr (hprev k hk))
  refine ⟨f,hf,hb,he,hr y,failure X x y e j π hj hs hp ha f hb hz,?_,?_⟩
  · rw [← projected_integral X x y e j _ s f he]
    exact Dual.compare X x y e j π _ hj hs hp hc f hf hb hz
  · have ht := integrated_count X x y e j π s _ hj hs hd C hD
    simpa only [affected,currentDifference,decide_eq_true_eq,ne_eq,observedBits_eq_iff] using ht

end Dual

end
end PaperMath.Bridge
