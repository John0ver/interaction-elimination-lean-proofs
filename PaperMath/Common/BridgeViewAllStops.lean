module

public import PaperMath.Common.BridgeViewRoute

/-! Stopped observations through a fixed stage, including all absorbing failures. -/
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

variable (t : A × E) (x : Word ι) (j : ℕ)

abbrev stopped (n : ℕ) (H : Public ι) (o : Reads ι) :=
  Path.stop (observedBits x) X.P t.1 (X.M.mulVec x) t.2 (X.answer x) j n H o

/-- All terminal outcomes at or before the target, including a wrong
answer and either party abandoning. The horizon is only a truncation
of a nonnegative expectation. -/
def endings : ℕ → Public ι → Reads ι → QueryTree ι (State ι)
  | 0, _, _ => .terminal none
  | n+1, H, o =>
    if X.P.expertAbandons (X.M.mulVec x) t.2 H then .terminal (some (H,o)) else
    match X.P.agent t.1 H o with
    | .query i => if X.P.allowed H i then .query i
        (fun b => endings n H (o ++ [(i,b)])) else .terminal none
    | .sendBit b => if X.P.parser H = .agent then
        endings n (H ++ [.paid .agent b]) o else .terminal none
    | .takeExpertBit => if X.P.parser H = .expert then
        endings n (H ++ [.paid .expert (X.P.expertBit (X.M.mulVec x) t.2 H)]) o else .terminal none
    | .submit b => if completed H = j ∨ b ≠ X.answer x (completed H) then .terminal (some (H,o))
        else endings n (H ++ [.submitted b]) o
    | .abandon => .terminal (some (H,o))
    | .stall => .terminal none

variable (n : ℕ) (H : Public ι) (o : Reads ι)

theorem endings_eq (w : Noise ι) :
    (endings X t x j n H o).evaluate (observedBits x) w = stopped X t x j n H o w := by
  induction n generalizing H o w with
  | zero => rfl
  | succ n ih =>
    unfold stopped
    rw [endings,Path.stop]
    split
    · rfl
    cases ha : X.P.agent t.1 H o <;> dsimp only
    all_goals first | rfl | split
    all_goals first | rfl | exact ih _ _ _

def test (j : ℕ) (g : State ι → ℝ) : Option (State ι) → ℝ
  | none => 0
  | some q => if completed q.1 = j then g q else 0

omit [Fintype ι] in
theorem test_bounds {M : ℝ} (g : State ι → ℝ) (hg : ∀ q, 0 ≤ g q ∧ g q ≤ M)
    (r : Option (State ι)) :
    0 ≤ test j g r ∧ test j g r ≤ M := by
  have h := (hg ([],[])).1.trans (hg ([],[])).2
  cases r with
  | none => exact ⟨le_rfl,h⟩
  | some q =>
    rw [test]
    split
    · exact hg _
    · exact ⟨le_rfl,h⟩

def avg (g : State ι → ℝ) :=
  (endings X t x j n H o).mean X.p (observedBits x) (test j g)

theorem avg_eq (g : State ι → ℝ) :
    avg X t x j n H o g = ∫ w, test j g (stopped X t x j n H o w) ∂X.noise := by
  symm
  simpa only [realizeStream_eq_evaluate,endings_eq,mean,avg,noise] using
    realizeStream_integral X.nonnegative X.le_one (observedBits x)
      (endings X t x j n H o) (test j g)

theorem avg_bounds {M : ℝ} (g : State ι → ℝ) (hg : ∀ q, 0 ≤ g q ∧ g q ≤ M) :
    0 ≤ avg X t x j n H o g ∧ avg X t x j n H o g ≤ M :=
  ⟨mean_nonneg X.nonnegative X.le_one _ _ _ (fun r => (test_bounds j g hg r).1),
   mean_le X.nonnegative X.le_one _ _ _ _ (fun _ => (test_bounds j g hg _).2)⟩

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
