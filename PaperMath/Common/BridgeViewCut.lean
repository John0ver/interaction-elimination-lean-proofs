module

public import PaperMath.Common.BridgeBeforeStop

/-! Equation (B.49). A common stopped record for two posterior draws with arbitrary expert states. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

variable {ι β Ω : Type*}

/-- Information common to the two continuations before a new paid bit.
Past private observations are already included in the function next. -/
structure Opening (ι β : Type*) where
  allowed : ι → Bool
  next : Reads ι → AgentAction ι β

namespace Opening
variable (S : Opening ι β)

/-- d records whether at least one expert abandons at this public history.
The value none is a stop without a submission. -/
abbrev gate (d : Ω → Bool) : Rules ι (Option β) Unit Ω Unit where
  parser _ := .agent
  allowed _ := S.allowed
  agent w _ r := if d w then .submit none else Before.cut (S.next r)
  expertBit _ _ := reply []
  expertAbandons _ _ _ := false

theorem gate_measurable [MeasurableSpace Ω] {d : Ω → Bool} (hd : Measurable d) :
    (S.gate d).MeasurablePolicy := by
  refine ⟨?_,?_,?_⟩
  · intro H r b
    let f (i : Bool) : AgentAction ι (Option β) :=
      if i then .submit none else Before.cut (S.next r)
    exact hd (show MeasurableSet {i | f i = b} from trivial)
  · intro t H b
    by_cases he : reply ([] : History (Option β)) H = b <;> simp [he]
  · intro t H b
    cases b <;> simp

variable (d : Ω → Bool) (x : ι → Bool)

abbrev read (z : Ω × Stream ι) := chosen (S.gate d) (fun _ => none) 0 [] x z

theorem read_iff (z : Ω × Stream ι) (b : Option β) (r : Reads ι) :
    S.read d x z = some ⟨b,r⟩ ↔
      ∃ n, (S.gate d).finiteTrace z.1 () () (fun _ => none) 0 n z.2 x =
        some (.chosen b [] r) :=
  chosen_iff _ _ _ _ _ _ _

theorem early (z : Ω × Stream ι) (h : d z.1 = true) :
    S.read d x z = some ⟨none,[]⟩ := by
  apply (S.read_iff d x z _ _).mpr
  exact ⟨1,by simp [Rules.finiteTrace,Rules.actualTrace,h,completed,QueryTree.evaluate]⟩

/-- No latent data are inspected during observation. -/
theorem equal_run {Ω' : Type*} (d' : Ω' → Bool) (u : Ω) (v : Ω')
    (he : d u = d' v) (w : Stream ι) (n : ℕ) (o : Reads ι) :
    ((S.gate d).actualTrace u () () (fun _ => none) 0 n [] o).evaluate x w =
      ((S.gate d').actualTrace v () () (fun _ => none) 0 n [] o).evaluate x w := by
  induction n generalizing w o with
  | zero => rfl
  | succ n ih =>
    rw [Rules.actualTrace,Rules.actualTrace]
    by_cases hd : d' v = true
    · simp [he,hd,completed]
    simp only [gate,he,hd,Bool.false_eq_true,↓reduceIte]
    cases h : S.next o with
    | query i =>
      simp only [Before.cut]
      by_cases hi : S.allowed i = true
      · simp only [hi,↓reduceIte,QueryTree.evaluate]
        exact ih _ _
      · simp [hi]
    | submit _ | stall | abandon | sendBit _ | takeExpertBit => rfl

abbrev trace (w : Stream ι) := S.read (fun _ : Unit => false) x ((),w)

theorem common (z : Ω × Stream ι) (h : d z.1 = false) :
    S.read d x z = S.trace x z.2 := by
  have he (b : Option β) (r) : S.read d x z = some ⟨b,r⟩ ↔
      S.trace x z.2 = some ⟨b,r⟩ := by
    rw [S.read_iff,trace,S.read_iff]
    exact exists_congr fun n => by
      unfold Rules.finiteTrace
      rw [S.equal_run d x (fun _ : Unit => false) z.1 () h z.2 n []]
  cases ht : S.trace x z.2 with
  | some b => exact (he b.value b.reads).mpr ht
  | none =>
    cases ha : S.read d x z with
    | none => rfl
    | some b =>
      have hn := (he b.value b.reads).mp ha
      simp [ht] at hn

end Opening

end PairLaw
end ViewTest

end
end PaperMath.Bridge
