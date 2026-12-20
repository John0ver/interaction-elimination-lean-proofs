module

public import PaperMath.Common.BridgeViewFresh

/-! Identify actual records on reaching a block and exclude any earlier queries to that block. -/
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

variable (t : A × E) (x : Word ι) (j : Fin m)

/-- A continuation extends its public prefix and has no more observations
of the current block than the initial count plus the horizon. Earlier
stages cannot see the block at all. -/
theorem trace_shape (l n : ℕ) (H : Public ι) (o : List (ι × Bool)) (hc : completed H ≤ l) :
    (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) l n H o).AllOutputs
      (fun r => match r with
        | .pending => True
        | .chosen _ K u => H <+: K ∧ completed K = l ∧
            tally (X.blockMask j) u ≤ tally (X.blockMask j) o + n ∧
            (l < j.val → tally (X.blockMask j) u = tally (X.blockMask j) o)) := by
  induction n generalizing H o with
  | zero =>
    intro r hr
    cases Option.some.inj hr
    trivial
  | succ n ih =>
    rw [Rules.actualTrace]
    split
    · intro r hr; contradiction
    cases ha : X.P.agent t.1 H o with
    | query i =>
      dsimp only
      split
      · rename_i hi
        intro b
        apply (ih H (o ++ [(i,b)]) hc).mono
        intro r hr
        cases r with
        | pending => trivial
        | chosen v K u =>
          obtain ⟨h₁,h₂,h₃,h₄⟩ := hr
          refine ⟨h₁,h₂,?_,?_⟩
          · rw [tally_snoc] at h₃
            split at h₃ <;> omega
          · intro h
            have he : (X.stage i).val = completed H := X.localQueries H i hi
            have hn : X.blockMask j i = false := decide_eq_false (by omega :
              ¬ (X.stage i).val = j.val)
            simp [h₄ h,tally_snoc,hn]
      · intro r hr; contradiction
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · apply (ih _ _ (by rwa [completed_paid])).mono
        intro r hr
        cases r with
        | pending => trivial
        | chosen v K u =>
          obtain ⟨h₁,h₂,h₃,h₄⟩ := hr
          exact ⟨List.IsPrefix.trans ⟨_,rfl⟩ h₁,h₂,by omega,h₄⟩
      · intro r hr; contradiction
    | submit b =>
      dsimp only
      split
      · rename_i he
        intro r hr
        cases Option.some.inj hr
        exact ⟨by simp,he,by omega,fun _ => rfl⟩
      · rename_i he
        split
        · apply (ih _ _ (by rw [completed_submitted]; omega)).mono
          intro r hr
          cases r with
          | pending => trivial
          | chosen v K u =>
            obtain ⟨h₁,h₂,h₃,h₄⟩ := hr
            exact ⟨List.IsPrefix.trans ⟨_,rfl⟩ h₁,h₂,by omega,h₄⟩
        · intro r hr; contradiction
    | abandon => intro r hr; contradiction
    | stall => intro r hr; cases Option.some.inj hr; trivial

theorem no_prior (z : Sample A E ι) :
    tally (X.blockMask j) (state X z j x).2 = 0 := by
  cases hj : j.val with
  | zero =>
    simp [state,hj,arrival,tally]
  | succ i =>
    cases ha : arrival X z x (i+1) with
    | none => simp [state,hj,ha,tally]
    | some q =>
      obtain ⟨n,H,o,hn,rfl⟩ := (next_iff X z x i q).mp ha
      have ht := (trace_shape X z.1 x j i n [] [] (by simp [completed])).evaluate
        (observedBits x) z.2 (.chosen _ H o) hn
      have he : tally (X.blockMask j) o = 0 := ht.2.2.2 (by omega)
      simp [state,hj,ha,he]

end Opening
end ViewTest

end
end PaperMath.Bridge
