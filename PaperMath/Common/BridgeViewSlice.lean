module

public import PaperMath.Common.BridgeViewIntegrable

/-! A stage-opening posterior with measurable hidden variables. Derive all finite integrability conditions of the two-root test. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E m} {Ω : Type*} [MeasurableSpace Ω]

/-- A stage opening with a specified posterior on hidden data.
The agent's private state and the public prefix are fixed here. -/
structure Slice (X : Experiment ι ρ A E m) (Ω : Type*) [MeasurableSpace Ω] where
  a : A
  j : Fin m
  H : Public ι
  o : List (ι × Bool)
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  x : Ω → ι → ZMod 2
  z : Ω → E
  hx : ∀ y, MeasurableSet {w | x w = y}
  hz : Measurable z
  entry : completed H = j.val
  width : stageWidth X.stage j ≤ 4
  past : ∃ y, ∀ᵐ w ∂μ, X.earlier j (x w) = y

namespace Slice

variable (s : Slice X Ω)
instance probability : IsProbabilityMeasure s.μ := s.prob

def label (w : Ω) := restrictRoot X.stage s.j (s.x w)

theorem fibers (u) : MeasurableSet {w | s.label w = u} := by
  have he : {w | s.label w = u} =
      ⋃ y : {y // restrictRoot X.stage s.j y = u}, {w | s.x w = y.val} := by
    ext w
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨s.x w,h⟩,rfl⟩
    · rintro ⟨y,h⟩
      unfold label
      rw [h]; exact y.property
  rw [he]
  exact MeasurableSet.iUnion fun y => s.hx y.val

def success (k : ℕ) (w : Ω) := win X s.a s.j k s.H s.o (s.x w) (s.z w)
def unpaid (k : ℕ) (w : Ω) := noBit X s.a s.j k s.H s.o (s.x w) (s.z w)
def count (k : ℕ) (w : Ω) := calls X s.a s.j k s.H s.o (s.x w) (s.z w)

theorem success_int (k : ℕ) : Integrable (s.success k) s.μ :=
  mixed X s.a s.j k s.H s.o s.x s.z s.hx s.hz (fun y => correct (X.answer y s.j.val))

theorem unpaid_int (k : ℕ) : Integrable (s.unpaid k) s.μ :=
  mixed X s.a s.j k s.H s.o s.x s.z s.hx s.hz (fun y => free (X.answer y s.j.val) s.H)

theorem count_int (k : ℕ) : Integrable (s.count k) s.μ :=
  mixed X s.a s.j k s.H s.o s.x s.z s.hx s.hz
    (fun y => used (X.blockMask s.j) (X.answer y s.j.val) s.H)

theorem success_le (k : ℕ) (w : Ω) : s.success k w ≤ 1 :=
  (le_add_of_nonneg_left (X.error_nonneg s.a (s.z w) s.j k s.H s.o (s.x w))).trans
    (win_bound X s.a s.j k s.H s.o (s.x w) (s.z w))

theorem unpaid_le (k : ℕ) (w : Ω) : s.unpaid k w ≤ s.success k w := by
  apply mean_mono X.nonnegative X.le_one
  intro r
  cases r with
  | none => simp [free,correct]
  | some r =>
    cases r with
    | pending => simp [free,correct]
    | chosen u H o =>
      simp only [free,correct]
      split_ifs <;> norm_num
      tauto

theorem unpaid_nn (k : ℕ) (w : Ω) : 0 ≤ s.unpaid k w := by
  apply mean_nonneg X.nonnegative X.le_one
  intro r
  cases r with
  | none => simp [free]
  | some r =>
    cases r with
    | pending => simp [free]
    | chosen u H o => simp only [free]; split <;> norm_num

theorem count_nn (k : ℕ) (w : Ω) : 0 ≤ s.count k w :=
  calls_bound X s.a s.j k s.H s.o (s.x w) (s.z w)

end Slice

end ViewTest

end
end PaperMath.Bridge
