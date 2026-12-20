module

public import PaperMath.Common.BridgeLabelDensity
public import PaperMath.Common.BridgeLabelCount
public import PaperMath.Common.BridgeLabelCompare
public import PaperMath.Common.BridgeKernelChain

/-! E.2. The exact four inequalities, retaining the projected mass of every continuation and both private variables. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

open scoped _root_.PaperMath.Bridge.Dual
variable (j : Fin m) (D : ι → Bool)

theorem projected_integral (f : Space A E ι → ℝ)
    (he : ∀ g : Space A E ι → ℝ, (∫ r, f r * g r ∂stoppedLaw X x y j x) =
        ∫ r, g r ∂projected X x y j) :
    (∫ r, Dual.attenuation D r * f r ∂stoppedLaw X x y j x) =
      ∫ z in X.G x j.val, Dual.attenuation D (record X x y j x z) ∂X.μ := by
  have h := he (Dual.attenuation D)
  rw [projected,integral_map (record_measurable X x y j x).aemeasurable
    (Dual.attenuation_measurable D).aestronglyMeasurable] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)

variable {κ : Type*} (S : Matrix κ ι (ZMod 2)) (C : X.Ledger) {δ : ℝ}

/-- E.2, including the density identity for every test function. Both
private random variables are retained, and abandonment may differ. -/
theorem appendix_E2 (hl : X.LabelBits S) (hr : X.Reliable δ)
    (hS : S.mulVec x = S.mulVec y)
    (hprev : ∀ i, (X.stage i).val < j.val → x i = y i)
    (hdiff : ∃ i, (X.stage i).val = j.val ∧ x i ≠ y i) :
    ∃ f : Space A E ι → ℝ, Measurable f ∧ (∀ r, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ g : Space A E ι → ℝ, (∫ r, f r * g r ∂stoppedLaw X x y j x) =
        ∫ r, g r ∂projected X x y j) ∧
      X.μ.real (X.G y (m-1))ᶜ ≤ δ ∧
      (∫ r, f r ∂stoppedLaw X x y j y) ≤ X.μ.real (X.G y (m-1))ᶜ ∧
      (∫ z in X.G x j.val,
        Dual.attenuation (Dual.affected X x y j) (record X x y j x z) ∂X.μ) ≤
        (∫ r, f r ∂stoppedLaw X x y j y) ∧
      (∫ z in X.G x j.val,
        (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter
          (fun i => (X.stage i).val = j.val ∧ x i ≠ y i), C.queries x z i) ∂X.μ) ≤
        ∫ z in X.G x j.val,
          Dual.attenuation (Dual.affected X x y j) (record X x y j x z) ∂X.μ := by
  obtain ⟨f,hf,hb,hz,he⟩ := density X x y j
  have hp := earlier_answers X.stage X.u x y j.val hprev
  obtain ⟨i,hi,hn⟩ := hdiff
  have ha : X.answer x j.val ≠ X.answer y j.val :=
    fun h => hn ((blockAnswer_eq_iff X.stage X.u x y j.val).mp h i hi)
  obtain ⟨hc,_⟩ := X.P.local_difference _ X.localQueries j.val (observedBits x) (observedBits y)
    (fun k hk => (observedBits_eq_iff x y k).mpr (hprev k hk))
  refine ⟨f,hf,hb,he,hr y,failure X x y j (hl x y hS) ha f hb hz,?_,?_⟩
  · rw [← projected_integral X x y j _ f he]
    apply compare X x y j _ hp hc f hf hb
    intro a
    exact hz _ (by simp [supported])
  · have ht := integrated_count X x y j C (Dual.affected X x y j)
    simpa only [Dual.affected,currentDifference,decide_eq_true_eq,ne_eq,observedBits_eq_iff] using ht

end EqualLabels

end
end PaperMath.Bridge
