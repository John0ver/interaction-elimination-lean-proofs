module

public import PaperMath.Common.BridgeSingleWeight

/-! H.15. Compare the same submission under opposite truths, before any indication of correctness. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy 


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (v : Point A E ι m) (x : Word ι)

variable (i : ι) (hi : X.stage i = v.2.1) (hM : X.M = 0)

include hi in
theorem opposite : target X v x ≠ target X v (changeBit i x) := by
  intro h
  exact change_self x i ((blockAnswer_eq_iff X.stage X.u x (changeBit i x) v.2.1.val).mp h
    i (congrArg Fin.val hi))

include hM hi

theorem same_event (k : ℕ) :
    (∫ w in Aₖ X v x k, (1/7:ℝ)^N X v x w ∂X.noise) ≤
      X.noise.real (part X v (changeBit i x) (target X v x) k) := by
  let y := changeBit i x
  have eq : X.M.mulVec x = X.M.mulVec y := by simp [hM]
  have hp : ∀ l, l < v.2.1.val → X.answer x l = X.answer y l :=
    earlier_answers X.stage X.u x y v.2.1.val fun a h =>
      change_other x i a (by rintro rfl; rw [hi] at h; omega)
  have hc (a) (h : observedBits x a ≠ observedBits y a) : X.blockMask v.2.1 a = true := by
    have ha : a = i := by
      by_contra hn
      exact h ((observedBits_eq_iff x y a).mpr (change_other x i a hn))
    simp [blockMask,ha,hi]
  have h := X.P.weighted_choice v.1.1.1 (X.M.mulVec x) v.1.1.2 (X.answer x)
    v.2.1.val k (q X v).1 (q X v).2 (observedBits x) (observedBits y) (X.blockMask v.2.1)
    hc X.low X.high
  have h0 : tally (X.blockMask v.2.1) (q X v).2 = 0 := no_prior X v.2.2 v.2.1 v.1
  rw [h0,pow_zero,one_mul,undiscounted] at h
  rw [← weight_eq,← part_mass]
  have ht : X.P.actualTrace v.1.1.1 (X.M.mulVec x) v.1.1.2 (X.answer x) v.2.1.val k
      (q X v).1 (q X v).2 =
      X.P.actualTrace v.1.1.1 (X.M.mulVec y) v.1.1.2 (X.answer y) v.2.1.val k
      (q X v).1 (q X v).2 := by
    rw [eq]
    exact X.P.before_feedback _ _ _ _ _ _ _ _ _
      (state_completed X v.1 v.2.1 v.2.2).le hp
  unfold fresh
  exact h.trans_eq (by rw [ht])

theorem transfer :
    (∫ w in A₀ X v x, (1/7:ℝ)^N X v x w ∂X.noise) ≤
      X.noise.real (emits X v (changeBit i x) (target X v x)) :=
  le_of_tendsto_of_tendsto' (weight_limit X v x)
    (part_limit X v (changeBit i x) (target X v x)) (same_event X v x i hi hM)
end Single

end
end PaperMath.Bridge
