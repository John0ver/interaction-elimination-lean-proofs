module

public import PaperMath.Common.BridgeDualReplay
public import PaperMath.Common.BridgeDualSubmission

/-! B.37. Identify the exact event of a stopped submission for every possible private tape and response sequence. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace Dual

variable {ι β T A E : Type*} (P : Rules ι β T A E)

variable (t v : T) (e : E)

theorem expected (H : History β) (c : AgentAction ι β) (b : β) :
    check P t v e H c = .submit b ↔ c = .submit b := by
  cases c <;> simp [check]
  split <;> simp

/-- In either response law, selecting the scripted answer is exactly
the indicated simultaneous stop with that action. -/
theorem selected (a : A) (d : T) (f : E) (u u' : ℕ → β) (j : ℕ)
    (x : ι → Bool) (w : Noise ι) (b : β) (π : History β) (r : Reads ι)
    (hj : completed π = j) (hs : safe P t v e π)
    (hp : ∀ k, k < j → u k = u' k) :
    chosen P u j π x (a,w) = some ⟨b,r⟩ ↔
      (∃ n, Path.stop x (pair P t v e) a d f u' j n [] [] w = some (π,r)) ∧
      P.agent a π r = .submit b := by
  rw [virtual_iff P t e u u' j π x (a,w) _ hp hs.1]
  have h₀ : completed ([] : History β) ≤ j := by simp [completed]
  have ha (n : ℕ) := agree P t v e a d f u' j n [] [] x w b π r h₀ hs
  constructor
  · rintro ⟨n,hn⟩
    have h := (ha n).mpr hn
    refine ⟨⟨n,Path.stops_of_submission x _ a d f u' j j n [] [] w h le_rfl h₀
      (fun _ => rfl)⟩,?_⟩
    exact (expected P t v e π _ b).mp
      (action_at_end (pair P t v e) a d f u' j n [] [] x w h)
  · rintro ⟨⟨n,hn⟩,hb⟩
    obtain ⟨ht,hv⟩ := active_prefix P t v e π hs π (List.prefix_refl _)
    have h : (pair P t v e).expertAbandons d f π = false := by simp [pair,ht,hv]
    refine ⟨n,(ha n).mp ?_⟩
    exact from_stop (pair P t v e) a d f u' j n [] [] x w hj h
      ((expected P t v e π _ b).mpr hb) hn

end Dual

end
end PaperMath.Bridge
