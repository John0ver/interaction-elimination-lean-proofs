module

public import PaperMath.Common.BridgeScriptImitate
public import PaperMath.Common.BridgeReportDiary

/-! B.13. The forced agent's retained observations and chosen value, on every tape and stream. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} (P : Rules ι β T A E)

structure Note (ι β : Type*) where
  value : β
  reads : List (ι × Bool)

instance [Countable ι] [Countable β] : Countable (Note ι β) :=
  Function.Injective.countable (f := fun r : Note ι β => (r.value,r.reads)) (by
    rintro ⟨b,o⟩ ⟨v,r⟩ h
    simpa using h)

instance : MeasurableSpace (Note ι β) := ⊤
instance : MeasurableSingletonClass (Note ι β) := ⟨fun _ => trivial⟩

abbrev Stream (ι : Type*) := ℕ → ι → Bool
abbrev Record (A ι β : Type*) := A × Note ι β

def mark (π : History β) : Option (PrefixTrace ι β) → Option (Note ι β)
  | some (.chosen b H o) => if H = π then some ⟨b,o⟩ else none
  | _ => none

theorem mark_eq (π : History β) (v : Option (PrefixTrace ι β)) (r : Note ι β) :
    mark π v = some r ↔ v = some (.chosen r.value π r.reads) := by
  rcases r with ⟨b,o⟩
  rcases v with _|(_|⟨v,H,l⟩)
  · simp [mark]
  · simp [mark]
  · by_cases h : H = π
    · simp [mark,h]
    · simp [mark,h]

variable (u : ℕ → β) (j : ℕ) (π : History β) (x : ι → Bool)

def trial (n : ℕ) (z : A × Stream ι) :=
  mark π ((shadow P (reply π)).finiteTrace z.1 () () u j n z.2 x)

/-- Abandonment, a different script and never reaching a submission
all give no retained observation. -/
def chosen := Report.pick (trial P u j π x) none

theorem trial_stable (z : A × Stream ι) (n l : ℕ) (hn : n ≤ l) (r : Note ι β)
    (h : trial P u j π x n z = some r) :
    trial P u j π x l z = some r :=
  (mark_eq _ _ _).mpr ((shadow P (reply π)).chosen_stable z.1 () () u j n l hn
    [] [] z.2 x _ _ _ ((mark_eq _ _ _).mp h))

theorem settles (z : A × Stream ι) :
    ∀ᶠ n in atTop, trial P u j π x n z = chosen P u j π x z := by
  by_cases h : ∃ n r, trial P u j π x n z = some r
  · obtain ⟨n,r,hn⟩ := h
    have ha : Report.settles (trial P u j π x) z (some r) :=
      (eventually_ge_atTop n).mono fun l hl => trial_stable P u j π x z n l hl r hn
    rw [chosen,Report.pick_eq _ _ _ _ ha]
    exact ha
  have ha : Report.settles (trial P u j π x) z none := by
    apply Eventually.of_forall
    intro n
    cases he : trial P u j π x n z with
    | none => rfl
    | some r => exact (h ⟨n,r,he⟩).elim
  rw [chosen,Report.pick_eq _ _ _ _ ha]
  exact ha

theorem chosen_iff (z : A × Stream ι) (r : Note ι β) :
    chosen P u j π x z = some r ↔
      ∃ n, (shadow P (reply π)).finiteTrace z.1 () () u j n z.2 x =
        some (.chosen r.value π r.reads) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (settles P u j π x z).exists
    exact ⟨n,(mark_eq _ _ _).mp (hn.trans h)⟩
  · rintro ⟨n,hn⟩
    obtain ⟨l,hl,he⟩ := ((eventually_ge_atTop n).and (settles P u j π x z)).exists
    exact he.symm.trans (trial_stable P u j π x z n l hl r ((mark_eq _ _ _).mpr hn))

end ScriptLaw

end
end PaperMath.Bridge
