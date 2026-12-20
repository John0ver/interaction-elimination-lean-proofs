module

public import PaperMath.Common.BinaryExperiment

/-! O.1. Equality of the actual full error event and the finite majority error for each binary world. -/
@[expose] public section
namespace PaperMath.Design.OneBit
noncomputable section
open scoped Classical
open Bridge Transcript Transcript.Protocol BSC Observation MeasureTheory


variable {p δ : ℝ} (hp : 1/8 ≤ p ∧ p ≤ 3/8) (n : ℕ) (b : Bool)

theorem yes (x : World) (z : Ω) :
    z ∈ (experiment hp n b).G x 0 ↔ (result hp n b x z).2 = true :=
  (majority n b).correct_iff _ _ _ z

theorem right (x : World) (v : Fin n → Bool) :
    guess n b v = (experiment hp n b).answer x 0 ↔ majorityBit v = observedBits x () := by
  have h : (experiment hp n b).answer x 0 = (x,b) := by
    simp [Experiment.answer,blockAnswer,experiment]
  rw [h,guess,Prod.mk.injEq,and_iff_left rfl]
  constructor
  · intro h'
    exact Program.bitCode.injective ((congrFun h' ()).trans
      (Program.bitCode.apply_symm_apply (x ())).symm)
  · intro h'
    funext i
    cases i
    rw [h']
    exact Program.bitCode.apply_symm_apply _

theorem law (x : World) (g : Bool → ℕ → ℝ) :
    (∫ z, g (result hp n b x z).2 (result hp n b x z).1.length ∂(experiment hp n b).μ) =
      ∑ w, bitObservationLaw p (observedBits x ()) n w *
        g (decide (guess n b w = (experiment hp n b).answer x 0)) n := by
  let X := experiment hp n b
  refine ((majority n b).outcome_avg (Measure.dirac ()) X.nonnegative X.le_one
    (X.M.mulVec x) (X.answer x) (observedBits x) g).trans ?_
  rw [integral_dirac]
  refine (samples_law p (observedBits x) (X.answer x) n (guess n b) g).trans ?_
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : guess n b w = X.answer x 0
  · simp [← show X = experiment hp n b from rfl, h]
  · simp [← show X = experiment hp n b from rfl, h]

theorem risk (x : World) :
    (experiment hp n b).μ.real ((experiment hp n b).G x 0)ᶜ =
      ∑ w, bitObservationLaw p (observedBits x ()) n w *
        if majorityBit w ≠ observedBits x () then 1 else 0 := by
  rw [← integral_indicator_one ((experiment hp n b).measurable_G x 0).compl]
  apply Eq.trans _ ((law hp n b x Strategy.failure).trans ?_)
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    simp [Set.indicator,yes,Strategy.failure]
    cases (result hp n b x z).2 <;> simp
  · apply Finset.sum_congr rfl
    intro w _
    by_cases h : majorityBit w = observedBits x () <;> simp [Strategy.failure,right,h]

theorem reliable (hd : 0 < δ) (he : δ ≤ 1/8) :
    (experiment hp (BoundedBlock.repetitions (1/δ)) b).Reliable δ := by
  intro x
  change (experiment hp _ b).μ.real ((experiment hp _ b).G x 0)ᶜ ≤ δ
  rw [risk]
  exact (binary_upper hd he hp).2.2.2 _

end
end PaperMath.Design.OneBit
