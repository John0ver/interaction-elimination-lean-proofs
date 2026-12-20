module

public import PaperMath.Common.BridgeViewAllPay

/-! Fubini identities for the actual stage endpoint and its continuation at a reached view. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

namespace EndView

variable (x : Word ι) (j : ℕ) {M : ℝ} (D : Pay ι M) (k : ℕ)

def path (z : Sample A E ι) := test j D.g (stopped X z.1 x j k [] [] z.2)

theorem path_bounds (z : Sample A E ι) : 0 ≤ path X x j D k z ∧ path X x j D k z ≤ M :=
  test_bounds _ _ D.bounds _

theorem path_int : Integrable (path X x j D k) X.μ := by
  apply (integrable_const M).mono'
  · exact (stopped_measurable X x j k [] [] (test j D.g)).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (path_bounds X x j D k z).1]
    exact (path_bounds X x j D k z).2

theorem avg_int :
    Integrable (fun t => avg X t x j k [] [] D.g) (X.privateA.prod X.privateE) := by
  simp only [avg_eq]
  exact (show Integrable (path X x j D k) ((X.privateA.prod X.privateE).prod X.noise)
    from path_int X x j D k).integral_prod_left

theorem path_integral :
    (∫ z, path X x j D k z ∂X.μ) =
      ∫ t, avg X t x j k [] [] D.g ∂(X.privateA.prod X.privateE) := by
  simp only [avg_eq]
  exact integral_prod _ (path_int X x j D k)

def seen (z : Sample A E ι) :=
  match arrival X z x j with
  | some (H,o) => avg X z.1 x j k H o D.g
  | none => 0

def preceding (t : A × E) := more X t x j D k

theorem seen_succ :
    seen X x (j+1) D k = finalValue X x j (preceding X x j D k) := by
  funext z
  by_cases h : z ∈ X.G x j
  · obtain ⟨n,K,o,_,hK⟩ := X.P.successTrace_witness _ _ _ _ z h
    simp only [seen,arrival,finalValue,record,hK,preceding,more,↓reduceIte]
  · have hs : X.P.successTrace (X.M.mulVec x) (X.answer x) j (observedBits x) z = none := by
      rw [Rules.successTrace,ite_eq_right h]
    simp only [seen,arrival,finalValue,record,hs,Test.none]

theorem seen_int : Integrable (seen X x j D k) X.μ := by
  cases j with
  | zero =>
    change Integrable (fun z : Sample A E ι => avg X z.1 x 0 k [] [] D.g) X.μ
    apply (integrable_const M).mono'
    · exact ((avg_measurable X x 0 k [] [] D.g).comp measurable_fst).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (avg_bounds X z.1 x 0 k [] [] _ D.bounds).1]
    exact (avg_bounds X _ _ _ _ _ _ _ D.bounds).2
  | succ j =>
    rw [seen_succ]
    exact final_int X x j (preceding X x j D k) (more_measurable X x j D k)

theorem seen_zero :
    (∫ z, seen X x 0 D k z ∂X.μ) = ∫ z, path X x 0 D k z ∂X.μ := by
  rw [path_integral]
  have hi : Integrable (seen X x 0 D k) ((X.privateA.prod X.privateE).prod X.noise) :=
    seen_int X x 0 D k
  apply (integral_prod _ hi).trans
  simp only [seen,arrival,integral_const,probReal_univ,one_smul]

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
