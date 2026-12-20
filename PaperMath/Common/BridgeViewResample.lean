module

public import PaperMath.Common.BridgeViewCompare
public import PaperMath.Common.BridgeViewOutcome

/-! Equality in the limit for any bounded successful statistic, with a fresh start at the realized opening. -/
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

variable (x : Word ι) (j k : ℕ) {M : ℝ}

theorem le_final (F : A × E → Test (X.answer x j) M)
    (hf : ∀ r, Measurable fun t => (F t).reward r) :
    (∫ z, outcome X x j F k z ∂X.μ) ≤ ∫ z, finalValue X x j F z ∂X.μ := by
  apply integral_mono (outcome_int X x j F hf k) (final_int X x j F hf)
  intro z
  unfold outcome finalValue record
  by_cases h : ∀ K o, X.tr k z x j ≠ some (.chosen (X.answer x j) K o)
  · rw [(F z.1).support _ h]
    exact ((F z.1).bounds _).1
  push Not at h
  obtain ⟨K,o,he⟩ := h
  rw [X.P.successTrace_eq _ _ _ _ z k K o he,he]

variable (D : Test (X.answer x (j+1)) M)

def later (t : A × E) := restart X t x j k D

theorem later_measurable (r : Result ι) :
    Measurable (fun t => (later X x j k D t).reward r) := by
  cases r with
  | none => exact measurable_const
  | some r =>
    cases r with
    | pending => exact measurable_const
    | chosen u K o =>
      by_cases h : u = X.answer x j
      · simp only [later,restart,h,↓reduceIte]
        exact fresh_measurable X _ _ _ _ _ _
      · simp only [later,restart,h,↓reduceIte]
        exact measurable_const

theorem again_eq : again X x (j+1) k D.reward = finalValue X x j (later X x j k D) := by
  funext z
  by_cases h : z ∈ X.G x j
  · obtain ⟨n,K,o,_,hK⟩ := X.P.successTrace_witness _ _ _ _ z h
    simp only [again,arrival,finalValue,record,hK,later,restart,↓reduceIte]
  · have hs : X.P.successTrace (X.M.mulVec x) (X.answer x) j (observedBits x) z = none := by
      rw [Rules.successTrace,ite_eq_right h]
    simp only [again,arrival,finalValue,record,hs,Test.none]

theorem base (T : Test (X.answer x 0) M) :
    (∫ z, again X x 0 k T.reward z ∂X.μ) =
    ∫ z, outcome X x 0 (fun _ => T) k z ∂X.μ := by
  rw [fixed_integral X x 0 (fun _ => T) (fun _ => measurable_const) k]
  have hi : Integrable (again X x 0 k T.reward) ((X.privateA.prod X.privateE).prod X.noise) :=
    again_int X x 0 k T.reward T.bounds
  apply (integral_prod _ hi).trans
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  simp only [again,arrival,integral_const,probReal_univ,one_smul,fixed]

variable (T : Test (X.answer x j) M)

/-- A first finite comparison and the uniform bound for every
observation horizon at the actual opening. -/
theorem between :
    (∫ z, outcome X x j (fun _ => T) k z ∂X.μ) ≤
      (∫ z, again X x j k T.reward z ∂X.μ) ∧
    (∫ z, again X x j k T.reward z ∂X.μ) ≤
      ∫ z, finalValue X x j (fun _ => T) z ∂X.μ := by
  cases j with
  | zero =>
    rw [base X x k T]
    exact ⟨le_rfl,le_final X x 0 k (fun _ => T) (fun _ => measurable_const)⟩
  | succ j =>
    let L := later X x j k T
    let G : A × E → Test _ _ := fun _ => T
    have hl := later_measurable X x j k T
    have hg : ∀ r, Measurable (fun t => (G t).reward r) := by
      intro r; exact (show Measurable (fun _ : A × E => T.reward r) from measurable_const)
    rw [again_eq X x j k T]
    constructor
    · apply le_trans _ (le_final X x j k L hl)
      rw [fixed_integral X x j L hl k,fixed_integral X x (j+1) G hg k]
      exact integral_mono (fixed_int X x (j+1) G hg k) (fixed_int X x j L hl k) fun t =>
        (restart_bounds X t x j T k k [] [] (by simp [completed])).2 le_rfl
    apply le_of_tendsto (outcome_limit X x j L hl)
    apply Eventually.of_forall
    intro n
    apply le_trans _ (le_final X x (j+1) (k+n) G hg)
    rw [fixed_integral X x j L hl n,fixed_integral X x (j+1) G hg (k+n)]
    exact integral_mono (fixed_int X x j L hl n) (fixed_int X x (j+1) G hg (k+n))
      fun t => (restart_bounds X t x j T k n [] [] (by simp [completed])).1

theorem again_limit :
    Tendsto (fun n => ∫ z, again X x j n T.reward z ∂X.μ) atTop
      (nhds (∫ z, finalValue X x j (fun _ => T) z ∂X.μ)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (outcome_limit X x j (fun _ => T) (fun _ => measurable_const))
    tendsto_const_nhds (fun n => (between X x j n T).1) (fun n => (between X x j n T).2)

end Opening
end ViewTest

end
end PaperMath.Bridge
