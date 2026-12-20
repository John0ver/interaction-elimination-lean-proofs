module

public import PaperMath.Common.TranscriptIntermediate

/-! Actual private abandonment is absorbing. At a successfully reached
submission the expert is still active at every public prefix leading to it.
This strengthens the bit-only compatibility needed by B.2 for use in B.5. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol.Rules
noncomputable section
open scoped Classical
variable {ι β T A E : Type*} (P : Rules ι β T A E)

def activeOn (t : T) (e : E) : History β → History β → Prop
  | H, [] => P.expertAbandons t e H ≠ true
  | H, b :: L => P.expertAbandons t e H ≠ true ∧ activeOn t e (H ++ [b]) L

def traceActive (t : T) (e : E) (H : History β) : PrefixTrace ι β → Prop
  | .pending => True
  | .chosen _ H' _ => ∃ L, H' = H ++ L ∧ P.activeOn t e H L

theorem active_step (t : T) (e : E) (H : History β) (b : PublicEvent β)
    (hn : P.expertAbandons t e H ≠ true) (v : PrefixTrace ι β)
    (hv : P.traceActive t e (H ++ [b]) v) : P.traceActive t e H v := by
  cases v with
  | pending => trivial
  | chosen a H' obs =>
    obtain ⟨L,hL,ha⟩ := hv
    exact ⟨b::L,hL.trans (List.append_assoc H [b] L),hn,ha⟩

theorem actualTrace_active (a : A) (t : T) (e : E) (truth : ℕ → β) (j n : ℕ)
    (H : History β) (priv : List (ι × Bool)) :
    (P.actualTrace a t e truth j n H priv).AllOutputs (P.traceActive t e H) := by
  induction n generalizing H priv with
  | zero =>
    intro v hv
    cases Option.some.inj hv
    trivial
  | succ n ih =>
    rw [actualTrace]
    split
    · intro v hv; contradiction
    · rename_i hn
      cases P.agent a H priv with
      | query i =>
        dsimp only
        split
        · exact fun b => ih H (priv ++ [(i,b)])
        · intro v hv; contradiction
      | abandon => intro v hv; contradiction
      | stall =>
        intro v hv
        cases Option.some.inj hv
        trivial
      | sendBit b =>
        dsimp only
        split
        · exact (ih (H ++ [.paid .agent b]) priv).mono (P.active_step t e H _ hn)
        · intro v hv; contradiction
      | takeExpertBit =>
        dsimp only
        split
        · exact (ih (H ++ [.paid .expert (P.expertBit t e H)]) priv).mono (P.active_step t e H _ hn)
        · intro v hv; contradiction
      | submit b =>
        dsimp only
        split
        · intro v hv
          cases Option.some.inj hv
          exact ⟨[],by simp,hn⟩
        · split
          · exact (ih (H ++ [.submitted b]) priv).mono (P.active_step t e H _ hn)
          · intro v hv; contradiction

theorem active_at_submission (a : A) (t : T) (e : E)
    (u : ℕ → β) (j n : ℕ) (w : ℕ → ι → Bool) (x : ι → Bool)
    (H : History β) (obs : List (ι × Bool))
    (he : P.finiteTrace a t e u j n w x = some (.chosen (u j) H obs)) :
    P.activeOn t e [] H := by
  have h := (P.actualTrace_active a t e u j n [] []).evaluate x w (.chosen (u j) H obs) he
  obtain ⟨L,hL,ha⟩ := h
  simpa [hL] using ha

end
end PaperMath.Transcript.Protocol.Rules
