module

public import PaperMath.Common.TranscriptRealization
public import PaperMath.Common.StoppedEventLimit

/-! Pathwise execution on the common infinite noise space. Finished finite
prefixes persist under larger analytic event budgets; unfinished prefixes are
pending. The eventual chosen-answer and failure events are actual unions of
finite events, not an assumed distributional limit. -/

@[expose] public section
namespace PaperMath
namespace Transcript
noncomputable section
open scoped Classical
namespace QueryTree
variable {ι β : Type*}

def evaluate (world : ι → Bool) : (tree : QueryTree ι β) → (ℕ → (ι → Bool)) → Option β
  | .terminal a, _ => a
  | .query i next, w => evaluate world (next (Bool.xor (world i) (w 0 i))) (fun k => w (k + 1))

theorem realizeFinite_eq_evaluate (world : ι → Bool) (n : ℕ) (tree : QueryTree ι β)
    (hd : tree.depth ≤ n) (w : ℕ → (ι → Bool)) :
    realizeFinite world n tree (TranscriptNoise.initialSegment n w) = evaluate world tree w := by
  induction n generalizing tree w with
  | zero =>
    cases tree with
    | terminal a => rfl
    | query i next => simp [depth] at hd
  | succ n ih =>
    cases tree with
    | terminal a => rfl
    | query i next =>
      exact ih (next (Bool.xor (world i) (w 0 i))) (depth_child_le hd _) (fun k => w (k + 1))

theorem realizeStream_eq_evaluate (world : ι → Bool) (tree : QueryTree ι β) (w : ℕ → (ι → Bool)) :
    realizeStream world tree w = evaluate world tree w :=
  realizeFinite_eq_evaluate world tree.depth tree le_rfl w

/-- Structural extension of a budget: only pending leaves may acquire more
execution. All chosen submissions and absorbing failures persist. -/
inductive Refines : QueryTree ι (Protocol.PrefixAnswer β) → QueryTree ι (Protocol.PrefixAnswer β) → Prop where
  | pending (tree) : Refines (.terminal (some .pending)) tree
  | terminal (a) : Refines (.terminal a) (.terminal a)
  | query (i) (left right : Bool → QueryTree ι (Protocol.PrefixAnswer β))
      (h : ∀ b, Refines (left b) (right b)) : Refines (.query i left) (.query i right)

theorem Refines.evaluate_stable {left right : QueryTree ι (Protocol.PrefixAnswer β)}
    (h : Refines left right) (world : ι → Bool) (w : ℕ → (ι → Bool))
    (hf : left.evaluate world w ≠ some .pending) : right.evaluate world w = left.evaluate world w := by
  induction h generalizing w with
  | pending tree => exact False.elim (hf rfl)
  | terminal a => rfl
  | query i left right h ih =>
    exact ih (Bool.xor (world i) (w 0 i)) (fun k => w (k + 1)) hf

end QueryTree
namespace Protocol.Rules
variable {ι β T A E : Type*}

theorem actual_refines_succ (P : Protocol.Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (target n : ℕ) (H : History β) (priv : List (ι × Bool)) :
    QueryTree.Refines (P.actual a t e truth target n H priv) (P.actual a t e truth target (n + 1) H priv) := by
  induction n generalizing H priv with
  | zero => exact .pending _
  | succ n ih =>
    rw [actual, actual]
    split
    · exact .terminal _
    · cases ha : P.agent a H priv with
      | query i =>
        dsimp only
        split
        · exact .query i _ _ (fun b => ih H (priv ++ [(i, b)]))
        · exact .terminal _
      | abandon => dsimp only; exact .terminal _
      | stall => dsimp only; exact .terminal _
      | sendBit b | takeExpertBit | submit b =>
        dsimp only
        repeat' first
          | exact ih _ _
          | exact QueryTree.Refines.terminal _
          | split

theorem forced_refines_succ (P : Protocol.Rules ι β T A E) (a : A)
    (n : ℕ) (H : History β) (script : List (PublicEvent β)) (priv : List (ι × Bool)) :
    QueryTree.Refines (P.forced a n H script priv) (P.forced a (n + 1) H script priv) := by
  induction n generalizing H script priv with
  | zero => exact .pending _
  | succ n ih =>
    simp only [forced]
    cases ha : P.agent a H priv with
    | query i =>
      dsimp only
      split
      · exact .query i _ _ (fun b => ih H script (priv ++ [(i, b)]))
      · exact .terminal _
    | abandon => dsimp only; exact .terminal _
    | stall => dsimp only; exact .terminal _
    | sendBit b | takeExpertBit | submit b =>
      dsimp only
      repeat' first
        | exact ih _ _ _
        | exact QueryTree.Refines.terminal _
        | split

def finiteOutcome (P : Protocol.Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (target n : ℕ) (w : ℕ → (ι → Bool)) (world : ι → Bool) : Option (PrefixAnswer β) :=
  (P.actual a t e truth target n [] []).evaluate world w

/-- A completed outcome is an actual finite witness, stable for all larger budgets. -/
theorem finiteOutcome_stable (P : Protocol.Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (target : ℕ) (w : ℕ → (ι → Bool)) (world : ι → Bool)
    {n m : ℕ} (hnm : n ≤ m) (hfin : P.finiteOutcome a t e truth target n w world ≠ some .pending) :
    P.finiteOutcome a t e truth target m w world = P.finiteOutcome a t e truth target n w world := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hs := (P.actual_refines_succ a t e truth target m [] []).evaluate_stable world w
      (by
        change P.finiteOutcome a t e truth target m w world ≠ some .pending
        rw [ih]
        exact hfin)
    exact hs.trans ih

def completedEvent (P : Protocol.Rules ι β T A E) (t : T) (truth : ℕ → β) (target : ℕ)
    (world : ι → Bool) (out : Option (PrefixAnswer β)) (n : ℕ) : Set ((A × E) × (ℕ → (ι → Bool))) :=
  {z | P.finiteOutcome z.1.1 t z.1.2 truth target n z.2 world = out}

theorem completedEvent_mono (P : Protocol.Rules ι β T A E) (t : T) (truth : ℕ → β) (target : ℕ)
    (world : ι → Bool) (out : Option (PrefixAnswer β)) (ho : out ≠ some .pending) :
    Monotone (P.completedEvent t truth target world out) := by
  intro n m hnm z hz
  change P.finiteOutcome z.1.1 t z.1.2 truth target m z.2 world = out
  have hn : P.finiteOutcome z.1.1 t z.1.2 truth target n z.2 world = out := hz
  rw [P.finiteOutcome_stable z.1.1 t z.1.2 truth target z.2 world hnm (by rw [hn]; exact ho), hn]

def eventualEvent (P : Protocol.Rules ι β T A E) (t : T) (truth : ℕ → β) (target : ℕ)
    (world : ι → Bool) (out : Option (PrefixAnswer β)) : Set ((A × E) × (ℕ → (ι → Bool))) :=
  {z | ∃ n, P.finiteOutcome z.1.1 t z.1.2 truth target n z.2 world = out}

theorem eventualEvent_eq_iUnion (P : Protocol.Rules ι β T A E) (t : T) (truth : ℕ → β) (target : ℕ)
    (world : ι → Bool) (out : Option (PrefixAnswer β)) :
    P.eventualEvent t truth target world out = ⋃ n, P.completedEvent t truth target world out n := by
  ext z
  simp [eventualEvent, completedEvent]

/-- The first actual analytic budget at which this completed outcome occurs.
The arbitrary value outside the eventual event creates no retained mass. -/
def completionBudget (P : Protocol.Rules ι β T A E) (t : T) (truth : ℕ → β) (target : ℕ)
    (world : ι → Bool) (out : Option (PrefixAnswer β))
    (z : (A × E) × (ℕ → (ι → Bool))) : ℕ :=
  if h : ∃ n, P.finiteOutcome z.1.1 t z.1.2 truth target n z.2 world = out then Nat.find h else 0

/-- The finite events are exactly truncations by the actual first-completion
budget, rather than an asserted exhaustion property. -/
theorem completedEvent_eq_truncation (P : Protocol.Rules ι β T A E) (t : T) (truth : ℕ → β) (target : ℕ)
    (world : ι → Bool) (out : Option (PrefixAnswer β)) (ho : out ≠ some .pending) (n : ℕ) :
    P.completedEvent t truth target world out n =
      StoppedEventLimit.truncation (P.eventualEvent t truth target world out)
        (P.completionBudget t truth target world out) n := by
  ext z
  constructor
  · intro hz
    have h : ∃ k, P.finiteOutcome z.1.1 t z.1.2 truth target k z.2 world = out := ⟨n, hz⟩
    refine ⟨h, ?_⟩
    change P.completionBudget t truth target world out z ≤ n
    rw [completionBudget, dite_eq_left h]
    exact Nat.find_min' h hz
  · rintro ⟨hz, hn⟩
    change ∃ k, P.finiteOutcome z.1.1 t z.1.2 truth target k z.2 world = out at hz
    change P.completionBudget t truth target world out z ≤ n at hn
    rw [completionBudget, dite_eq_left hz] at hn
    exact P.completedEvent_mono t truth target world out ho hn (Nat.find_spec hz)

section Limit
open MeasureTheory
open scoped ENNReal
variable [MeasurableSpace A] [MeasurableSpace E]

/-- Actual completed-prefix event exhaustion on one probability space. This
uses the proved pathwise budget stability, without a common finite cap. -/
theorem eventual_weighted_mass_eq_iSup (P : Protocol.Rules ι β T A E) (t : T)
    (truth : ℕ → β) (target : ℕ) (world : ι → Bool) (out : Option (PrefixAnswer β))
    (ho : out ≠ some .pending) (μ : Measure ((A × E) × (ℕ → (ι → Bool))))
    (k : ((A × E) × (ℕ → (ι → Bool))) → ℝ≥0∞) :
    (∫⁻ z in P.eventualEvent t truth target world out, k z ∂μ) =
      ⨆ n : ℕ, ∫⁻ z in P.completedEvent t truth target world out n, k z ∂μ := by
  rw [eventualEvent_eq_iUnion]
  exact setLIntegral_iUnion_of_directed k (P.completedEvent_mono t truth target world out ho).directed_le

/-- A future success event may depend on all original tapes and the full noise
stream. Intersecting it with the actual finite prefix events still exhausts its
retained mass, without any future-independence assumption. -/
theorem future_success_weighted_mass_eq_iSup (P : Protocol.Rules ι β T A E) (t : T)
    (truth : ℕ → β) (target : ℕ) (world : ι → Bool) (out : Option (PrefixAnswer β))
    (ho : out ≠ some .pending) (μ : Measure ((A × E) × (ℕ → (ι → Bool))))
    (Γ : Set ((A × E) × (ℕ → (ι → Bool)))) (k : ((A × E) × (ℕ → (ι → Bool))) → ℝ≥0∞) :
    (∫⁻ z in Γ ∩ P.eventualEvent t truth target world out, k z ∂μ) =
      ⨆ n : ℕ, ∫⁻ z in Γ ∩ P.completedEvent t truth target world out n, k z ∂μ := by
  rw [eventualEvent_eq_iUnion, Set.inter_iUnion]
  apply setLIntegral_iUnion_of_directed
  apply Monotone.directed_le
  intro n m hnm z hz
  exact ⟨hz.1, P.completedEvent_mono t truth target world out ho hnm hz.2⟩

/-- Once the finite scripted likelihood inequalities are established, their
expert factor passes unchanged to the actual unbounded retained event. -/
theorem future_success_comparison_limit (P : Protocol.Rules ι β T A E) (t : T)
    (truth : ℕ → β) (target : ℕ) (world : ι → Bool) (out : Option (PrefixAnswer β))
    (ho : out ≠ some .pending) (μ : Measure ((A × E) × (ℕ → (ι → Bool))))
    (Γ : Set ((A × E) × (ℕ → (ι → Bool)))) (k : ((A × E) × (ℕ → (ι → Bool))) → ℝ≥0∞)
    (a δ : ℝ≥0∞)
    (hfinite : ∀ n, a * (∫⁻ z in Γ ∩ P.completedEvent t truth target world out n, k z ∂μ) ≤ δ) :
    a * (∫⁻ z in Γ ∩ P.eventualEvent t truth target world out, k z ∂μ) ≤ δ := by
  rw [P.future_success_weighted_mass_eq_iSup t truth target world out ho μ Γ k, ENNReal.mul_iSup]
  exact iSup_le hfinite

end Limit

end Protocol.Rules
end
end Transcript
end PaperMath
