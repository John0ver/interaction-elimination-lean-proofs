module

public import PaperMath.Common.TranscriptSignature

/-! Deterministic public-prefix extraction from the actual successful signature.
Submitted values are reconstructed only from preceding truths; expert inputs
remain its record, original tape, and fixed public history. -/

@[expose] public section
namespace PaperMath
namespace Transcript
noncomputable section
open scoped Classical
namespace QueryTree
variable {ι β : Type*}

theorem AllOutputs.evaluate {Q : β → Prop} {tree : QueryTree ι β} (h : tree.AllOutputs Q)
    (world : ι → Bool) (w : ℕ → (ι → Bool)) (b : β) (hb : tree.evaluate world w = some b) : Q b := by
  induction tree generalizing w with
  | terminal a => exact h b hb
  | query i next ih => exact ih _ (h _) (fun k => w (k + 1)) hb

end QueryTree
namespace Protocol.Rules
variable {ι β T A E : Type*}

/-- The finite public prefix strictly before the target complete submission,
decoded from paid bits/completion markers and preceding truths. -/
def decodePrefix (P : Rules ι β T A E) (truth : ℕ → β) (target : ℕ) :
    History β → List SignatureEvent → Option (History β)
  | _, [] => none
  | H, .paid bit :: rest => P.decodePrefix truth target (H ++ [.paid (P.parser H) bit]) rest
  | H, .completion :: rest => if completed H = target then some H else
      P.decodePrefix truth target (H ++ [.submitted (truth (completed H))]) rest

/-- The parser and preceding truths reconstruct the actual valid public script
exactly; the current submitted value is never part of that script. -/
theorem decodePrefix_validScript (P : Rules ι β T A E) (truth : ℕ → β) (target : ℕ)
    (H : History β) (suffix : List (PublicEvent β)) (rest : List SignatureEvent)
    (hv : P.ValidScript truth target H suffix) :
    P.decodePrefix truth target H (signature suffix ++ .completion :: rest) = some (H ++ suffix) := by
  induction suffix generalizing H with
  | nil => simp [signature, decodePrefix, show completed H = target from hv]
  | cons event tail ih =>
    cases event with
    | paid who bit =>
      simp only [signature, List.map_cons, List.cons_append, decodePrefix]
      rw [hv.1]
      simpa [signature, List.append_assoc] using ih (H ++ [PublicEvent.paid who bit]) hv.2
    | submitted value =>
      simp only [signature, List.map_cons, List.cons_append, decodePrefix]
      rw [ite_eq_right (Nat.ne_of_lt hv.1), ← hv.2.1]
      simpa [signature, List.append_assoc] using ih (H ++ [PublicEvent.submitted value]) hv.2.2

/-- Full success with a paid-bit signature determines its last-stage public
prefix and forces the original expert tape to be compatible with that prefix. -/
theorem successWithSignature_decodes_compatible (P : Rules ι β T A E) (t : T)
    (truth : ℕ → β) (lastStage : ℕ) (world : ι → Bool) (s : List SignatureEvent)
    (z : (A × E) × (ℕ → (ι → Bool)))
    (hz : z ∈ P.successWithSignature t truth lastStage world s) :
    ∃ script, P.decodePrefix truth lastStage [] s = some script ∧
      P.ValidScript truth lastStage [] script ∧ P.Compatible t z.1.2 [] script := by
  obtain ⟨n, H, obs, hn, hs⟩ := hz
  have ht := (P.actualTrace_allOutputs z.1.1 t z.1.2 truth lastStage n [] [] (by simp [completed])).evaluate
    world z.2 (.chosen (truth lastStage) H obs) hn
  obtain ⟨script, hH, hv, hc⟩ := ht
  simp only [List.nil_append] at hH
  subst H
  refine ⟨script, ?_, hv, hc⟩
  rw [← hs]
  simpa [signature, List.map_append] using
    P.decodePrefix_validScript truth lastStage [] script [] hv

/-- A fixed decoded script depends only on signature and preceding truths.
Every actual successful run lies in its expert-tape compatibility event. -/
theorem successWithSignature_subset_expert (P : Rules ι β T A E) (t : T)
    (truth : ℕ → β) (lastStage : ℕ) (world : ι → Bool) (s : List SignatureEvent)
    (script : History β) (hscript : P.decodePrefix truth lastStage [] s = some script) :
    P.successWithSignature t truth lastStage world s ⊆
      {z | P.Compatible t z.1.2 [] script} := by
  intro z hz
  obtain ⟨script', hd, _, hc⟩ := P.successWithSignature_decodes_compatible t truth lastStage world s z hz
  rw [hscript] at hd
  cases Option.some.inj hd
  exact hc

end Protocol.Rules
end
end Transcript
end PaperMath
