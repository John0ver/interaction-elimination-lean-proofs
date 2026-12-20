module

public import PaperMath.Common.BridgeScriptProjected
public import PaperMath.Common.SignedMeans

/-! Lemma B.2 via the projected density, with actual ledger counts at every changed coordinate. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment


namespace ScriptLaw

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {δ : ℝ}

theorem appendix_B2 (C : X.Ledger) (hr : X.Reliable δ)
    (x : ι → ZMod 2) (j : Fin m) (s : List SignatureEvent) :
    X.q x s ≤ X.P.alpha X.privateE (X.answer x) j.val s (X.M.mulVec x) ∧
    ∀ y, (∀ i, (X.stage i).val < j.val → x i = y i) →
      (∃ i, (X.stage i).val = j.val ∧ x i ≠ y i) →
      X.P.alpha X.privateE (X.answer x) j.val s (X.M.mulVec y) *
        (∫ z in X.signed x (m-1) s,
          (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => (X.stage i).val = j.val ∧ x i ≠ y i),
            C.queries x z i) ∂X.μ) ≤ δ := by
  have hj : j.val ≤ m-1 := by omega
  refine ⟨X.P.q_le_alpha X.privateA X.privateE X.nonnegative X.le_one _ _ _ _ hj _ _,?_⟩
  rintro y hy ⟨i,hi,hne⟩
  have ha : X.answer x j.val ≠ X.answer y j.val :=
    fun h => hne ((blockAnswer_eq_iff X.stage X.u x y j.val).mp h i hi)
  obtain ⟨hc,hD⟩ := X.P.local_difference _ X.localQueries j.val (observedBits x) (observedBits y)
    (fun k hk => (observedBits_eq_iff x y k).mpr (hy k hk))
  have h := signed_comparison X.P X.measurable X.privateA X.privateE X.nonnegative X.le_one
    (X.M.mulVec x) (X.M.mulVec y) (X.answer x) (X.answer y) (m-1) j.val hj
    (observedBits x) (observedBits y) _ s (earlier_answers X.stage X.u x y j.val hy)
    ha hc hD X.low X.high
  simp only [currentDifference,decide_eq_true_eq,ne_eq,observedBits_eq_iff] at h
  apply le_trans _ (h.trans (hr y))
  apply le_of_eq
  congr 1
  apply setIntegral_congr_ae (X.measurable_signed x (m-1) s)
  filter_upwards [C.records x] with z hz
  rintro ⟨n,H,obs,he,_⟩
  have ht := X.P.successTrace_eq _ _ _ _ z n H obs he
  have ho := ((hz (m-1) le_rfl n H obs he).2 rfl).1
  simp only [Rules.successCalls,ht,successReads,ho,Ledger.queries]

end ScriptLaw

end
end PaperMath.Bridge
