module

public import PaperMath.Appendix.B2General

/-! B.12–B.13. Prescribed expert replies and the virtual experiment without private abandonment. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} (P : Rules ι β T A E)

/-- A public reply table independent of the expert's record and tape.
It is used only to analyze paths with the indicated final public prefix. -/
def reply (π H : History β) : Bool :=
  match π[H.length]? with
  | some (.paid .expert b) => b
  | _ => false

def follows (g : History β → Bool) (π : History β) : Prop :=
  ∀ H b tail, π = H ++ (.paid .expert b :: tail) → g H = b

theorem reply_follows (π : History β) : follows (reply π) π := by
  rintro H b tail rfl
  simp [reply]

theorem after_prefix (t : T) (e : E) (H B L : History β)
    (hc : P.Compatible t e H (B ++ L)) : P.Compatible t e (H ++ B) L := by
  induction B generalizing H with
  | nil => simpa using hc
  | cons d B ih =>
    rw [← List.singleton_append,← List.append_assoc]
    apply ih
    cases d with
    | submitted => exact hc
    | paid s b =>
      cases s with
      | agent => exact hc
      | expert => exact hc.2

theorem compatible_follows (t : T) (e : E) (π : History β) (hc : P.Compatible t e [] π) :
    follows (P.expertBit t e) π := by
  rintro H b tail rfl
  have h := after_prefix P t e [] H (.paid .expert b :: tail) hc
  rw [List.nil_append,Rules.Compatible] at h
  exact h.1

/-- Suppress expert abandonment for the virtual comparison only. The
agent keeps all of its original queries, submissions and private tape. -/
def shadow (g : History β → Bool) : Rules ι β Unit A Unit where
  parser := P.parser
  allowed := P.allowed
  agent := P.agent
  expertBit _ _ := g
  expertAbandons _ _ _ := false

theorem shadow_measurable [MeasurableSpace A] [MeasurableSpace E] (hm : P.MeasurablePolicy)
    (g : History β → Bool) : (shadow P g).MeasurablePolicy := by
  refine ⟨hm.action,?_,?_⟩
  · intro t H b
    by_cases h : g H = b <;> simp [shadow,h]
  · intro t H b
    cases b <;> simp [shadow]

end ScriptLaw

end
end PaperMath.Bridge
