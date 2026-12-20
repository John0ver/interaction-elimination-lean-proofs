module

public import PaperMath.Common.BridgeViewActualSlice

/-! Measurability of the finite-input view partition on the original tape and noise space. -/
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

/-- The set of possible public actions is countable even for arbitrary tapes. -/
theorem event_countable [Countable β] : Countable (PublicEvent β) := by
  let code : PublicEvent β → (Bool × Bool) ⊕ β
    | .paid .agent b => .inl (false,b)
    | .paid .expert b => .inl (true,b)
    | .submitted u => .inr u
  apply Function.Injective.countable (f := code)
  intro a b
  cases a with
  | paid s x => cases s <;> cases b <;> simp [code] <;> rename_i t y <;> cases t <;> simp
  | submitted u => cases b with
    | submitted v => simp [code]
    | paid t y => cases t <;> simp [code]


theorem choose_measurable {U Z : Type*} [MeasurableSpace Z] [Countable U]
    {r : Z → U} (hr : ∀ c, MeasurableSet {w | r w = c})
    {g : Z → ℝ} (h : ∀ c, ∃ f : Z → ℝ, Measurable f ∧ ∀ w, r w = c → g w = f w) :
    Measurable g := by
  choose f hf he using h
  intro T hT
  have heq : g ⁻¹' T = ⋃ c, {w | r w = c} ∩ f c ⁻¹' T := by
    ext w
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage]
    constructor
    · intro hw
      exact ⟨r w,rfl,by rwa [← he _ w rfl]⟩
    · rintro ⟨c,hc,hw⟩
      rwa [he c w hc]
  exact heq.symm ▸ MeasurableSet.iUnion fun c => (hr c).inter (hf c hT)

variable (j : Fin m)

abbrev Table (ι : Type*) := Word ι → Option (State ι)

def table (z : Sample A E ι) : Table ι := fun y => arrival X z y j.val

theorem table_fiber (r : Table ι) :
    MeasurableSet {z | table X j z = r} := by
  have h : {z | table X j z = r} = ⋂ x, {z | arrival X z x j.val = r x} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,table,funext_iff]
  rw [h]
  exact MeasurableSet.iInter fun x => arrival_measurable X x j.val (fun a => a = r x)

/-- The table is a mathematical partition. No tape is required to have
a countable support, and the table is never supplied to the agent. -/
theorem by_table {g : Sample A E ι → ℝ}
    (h : ∀ r : Table ι, ∃ f : Sample A E ι → ℝ, Measurable f ∧
      ∀ w, table X j w = r → g w = f w) :
    Measurable g := by
  have : Countable (PublicEvent (BlockAnswer ι)) := event_countable
  exact choose_measurable (table_fiber X j) h

def tableKey (r : Table ι) (x y : Word ι) : Bool :=
  decide (X.earlier j y = X.earlier j x ∧ r y = r x)

theorem table_key (z : Sample A E ι) (r : Table ι) (hr : table X j z = r) :
    key X z j = tableKey X j r := by subst r; rfl

theorem weight_measurable (x : Word ι) : Measurable (fun z => weight X z j x) := by
  intro T _
  exact arrival_measurable X x j.val (fun a => (if a.isSome then prior x else 0) ∈ T)

end Opening
end ViewTest

end
end PaperMath.Bridge
