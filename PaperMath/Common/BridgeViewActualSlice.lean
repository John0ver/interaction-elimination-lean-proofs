module

public import PaperMath.Common.BridgeViewLaw
public import PaperMath.Common.BridgeViewArrival

/-! B.40–B.52. Construct a starting slice from the realized past and disintegrate with respect to its finite hidden-word fiber. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy FiniteConditioning
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (z : Sample A E ι) (j : Fin m) (x : Word ι)

/-- The second branch has zero opening weight. It only totalizes a
function so that the same integrals can be used on the ambient space. -/
def state : State ι :=
  (arrival X z x j.val).getD
    (List.replicate j.val (.submitted (0,false)),[])

theorem state_eq {q : State ι} (hq : arrival X z x j.val = some q) :
    state X z j x = q := by simp [state,hq]

theorem state_completed : completed (state X z j x).1 = j.val := by
  cases h : arrival X z x j.val with
  | some q => rw [state_eq X z j x h]; exact completed_entry X z x _ h
  | none =>
    simp only [state,h,Option.getD_none]
    simp [completed,List.countP_replicate]

theorem same_state (y : Word ι) (h : key X z j y = key X z j x) :
    state X z j y = state X z j x ∧ weight X z j y = weight X z j x := by
  have he := ((key_eq X z j y x).mp h).2
  simp only [state,weight,he,prior,and_self]

/-- Both policy tapes are held fixed in the starting view of B.6. -/
def slice (hb : stageWidth X.stage j ≤ 4) : Slice X (Word ι) where
  a := z.1.1
  j := j
  H := (state X z j x).1
  o := (state X z j x).2
  μ := law (key X z j) x
  prob := inferInstance
  x := id
  z := fun _ => z.1.2
  hx _ := Set.Finite.measurableSet (Set.toFinite _)
  hz := measurable_const
  entry := state_completed X z j x
  width := hb
  past := ⟨X.earlier j x,(supported (key X z j) x).mono fun y h => ((key_eq X z j y x).mp h).1⟩

theorem same_arrival :
    ∀ᵐ y ∂law (key X z j) x, arrival X z y j.val = arrival X z x j.val :=
  (supported (key X z j) x).mono fun y h => ((key_eq X z j y x).mp h).2

/-- Integrate any cost which may depend both on the common starting
state and on the sampled hidden word. -/
theorem disintegrate (g : State ι → Word ι → ℝ) :
    (∑ w, weight X z j w * ∫ y, g (state X z j w) y ∂law (key X z j) w) =
      ∑ w, weight X z j w * g (state X z j w) w := by
  let f (w : Word ι) :=
    if (arrival X z w j.val).isSome then g (state X z j w) w else 0
  have h (w) : weight X z j w * g (state X z j w) w = prior w * f w := by
    unfold weight f
    split <;> ring
  simp_rw [h]
  rw [← tower (key X z j) f]
  apply Finset.sum_congr rfl
  intro w _
  have he : (∫ y, f y ∂law (key X z j) w) =
      ∫ y, (if (arrival X z w j.val).isSome then g (state X z j w) y else 0)
        ∂law (key X z j) w := by
    apply integral_congr_ae
    filter_upwards [supported (key X z j) w] with y hy
    simp only [f,(same_state X z j w y hy).1,((key_eq X z j y w).mp hy).2]
  rw [he,weight]
  split <;> simp

end Opening
end ViewTest

end
end PaperMath.Bridge
