module

public import PaperMath.Common.BridgeReportFlag
public import PaperMath.Common.BridgeReportDecode

/-! H.3–H.5. The analytic record and an explicit measurable estimator with error controlled by the whole-chain risk. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

/-- A finite observation of the agent tape, the first failure and the
chronological binary word. The private expert tape is not an argument. -/
structure Statistic (A : Type*) [MeasurableSpace A] (m : ℕ) (U : Type*) where
  read : A → Option (Fin m) → List Bool → U
  fibers : ∀ j B u, MeasurableSet {a | read a j B = u}

def estimate : Statistic A m (Option (Word ι)) where
  read a j B := if j = none then candidate X a B else none
  fibers j B u := by
    by_cases h : j = none
    · simp only [h,↓reduceIte]
      exact candidate_measurable X B u
    · by_cases hu : (none : Option (Word ι)) = u <;> simp [h,hu]

def observe {U : Type*} (S : Statistic A m U) (x : Word ι) (z : Sample A E ι) :=
  S.read z.1.1 (flag X x z) (diary X x z)

theorem observe_measurable {U : Type*} (S : Statistic A m U) (x : Word ι) (u : U) :
    MeasurableSet {z | observe X S x z = u} := by
  have h : {z | observe X S x z = u} =
      ⋃ j, ⋃ B, {z | flag X x z = j} ∩ {z | diary X x z = B} ∩
        {z : Sample A E ι | S.read z.1.1 j B = u} := by
    ext z
    simp [observe]
  rw [h]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun B =>
    ((flag_measurable X x j).inter (diary_measurable X x B)).inter
      ((S.fibers j B u).preimage (by fun_prop))

theorem estimate_eq (hm : 1 ≤ m) (x : Word ι) (z : Sample A E ι) :
    observe X (estimate X) x z =
      if flag X x z = none then some x else none := by
  by_cases h : flag X x z = none
  · have hc := diary_replay X x z ((flag_success X x z hm).mp h)
    simp only [observe,estimate,h,↓reduceIte]
    exact (candidate_some X _ _ x).mpr hc
  · simp [observe,estimate,h]

def guess (x : Word ι) (z : Sample A E ι) :=
  (observe X (estimate X) x z).getD 0

theorem guess_success (hm : 1 ≤ m) (x : Word ι) (z : Sample A E ι)
    (h : z ∈ X.G x (m-1)) : guess X x z = x := by
  rw [guess,estimate_eq X hm,ite_eq_left ((flag_success X x z hm).mpr h)]
  rfl

theorem guess_error {δ : ℝ} (hm : 1 ≤ m) (hr : X.Reliable δ) (x : Word ι) :
    X.μ.real {z | guess X x z ≠ x} ≤ δ := by
  apply le_trans _ (hr x)
  exact measureReal_mono fun z hz hg => hz (guess_success X hm x z hg)

end Report

end
end PaperMath.Bridge
