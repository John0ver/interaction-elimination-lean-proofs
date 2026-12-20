module

public import PaperMath.Common.BridgeDualChain

/-! B.36 and Lemma B.5 from the two stopped simulations. Future input completions can differ for every alternative. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Dual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

variable (e : E) (j : Fin m) (s : List SignatureEvent) (C : X.Ledger)
    {ε w γ K : ℝ}

/-- The conditional means in B.36 are means of the original total
query counts, even though the comparison used the stopped law. -/
theorem jensen (D : Finset ι)
    (hf : ∀ i, Integrable (fun z => (C.queries x z i : ℝ)) X.μ)
    (hq : 0 < X.q x s) :
    X.q x s * Real.exp (-(Real.log 7) * ∑ i ∈ D, X.signedMean x s i) ≤
      ∫ z in X.signed x (m-1) s, (1/7:ℝ) ^ (∑ i ∈ D, C.queries x z i) ∂X.μ := by
  have hi : Integrable (fun z => ((∑ i ∈ D, C.queries x z i : ℕ):ℝ)) X.μ := by
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ fun i _ => hf i
  have he : (∫ z in X.signed x (m-1) s, ((∑ i ∈ D, C.queries x z i : ℕ):ℝ) ∂X.μ) /
      X.q x s = ∑ i ∈ D, X.signedMean x s i := by
    simp only [Nat.cast_sum,C.actual_signedMean]
    rw [integral_finsetSum _ (fun i _ => (hf i).integrableOn.integrable),Finset.sum_div]
  rw [← he]
  have hm : Measurable (fun z => ∑ i ∈ D, C.queries x z i) :=
    Finset.measurable_sum D (fun i _ => C.measurable_count x i)
  exact conditional_jensen hm _ hi.integrableOn hq

theorem replay_congr (a : ι → ZMod 2)
    (ha : ∀ i, (X.stage i).val < j.val → a i = x i) :
    X.replay e j a s = X.replay e j x s := by
  funext t
  unfold Experiment.replay
  rw [X.P.decodePrefix_congr (X.answer a) (X.answer x) j.val
    (earlier_answers X.stage X.u a x j.val ha) [] (by simp [completed]) s]

variable [Subsingleton E]

theorem appendix_B36 (hw : 0 < w) (hg : 0 ≤ γ) (hK : C.Budget w γ K)
    (hr : X.Reliable ε) (hq : 0 < X.q x s)
    (hprev : ∀ i, (X.stage i).val < j.val → x i = y i)
    (hdiff : ∃ i, (X.stage i).val = j.val ∧ x i ≠ y i)
    (hy : X.replay e j x s (X.M.mulVec y)) :
    X.q x s * Real.exp (-(Real.log 7) * ∑ i ∈ differingCoordinates
      (currentRestriction X.stage j.val x) (currentRestriction X.stage j.val y),
        X.signedMean x s i.val) ≤ ε := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃,he⟩ := Dual.appendix_B37 X x y e j s C hr hq hprev hdiff hy
  rw [sum_current_difference X.stage j x y (X.signedMean x s)]
  apply (jensen X x s C _ (C.queries_integrable hw hg hK x) hq).trans
  exact he.ge.trans (h₃.trans (h₂.trans h₁))

theorem appendix_B5 (hw : 0 < w) (hg : 0 ≤ γ) (hK : C.Budget w γ K)
    (hr : X.Reliable ε) (a : ι → ZMod 2)
    (ha : ∀ i, (X.stage i).val < j.val → a i = x i) (hq : 0 < X.q x s) :
    AdmissibleCell (stageKnowledge (rowSpace X.M) X.stage j.val) (X.deterministicCell e j a s) ∧
    ∀ b ∈ X.deterministicCell e j a s, b ≠ currentRestriction X.stage j.val x →
      X.q x s * Real.exp (-(Real.log 7) *
        ∑ i ∈ differingCoordinates (currentRestriction X.stage j.val x) b,
          X.signedMean x s i.val) ≤ ε := by
  refine ⟨⟨⟨_,X.deterministic_root e j a x s ha hq⟩,X.deterministic_saturated e j a s⟩,?_⟩
  rintro b ⟨y,hy,rfl,hb⟩ hn
  rw [replay_congr X x e j s a ha] at hb
  exact Dual.appendix_B36 X x y e j s C hw hg hK hr hq
    (fun i hi => (ha i hi).symm.trans (hy i hi)) (exists_difference X.stage j x y hn) hb

end Dual

end
end PaperMath.Bridge
