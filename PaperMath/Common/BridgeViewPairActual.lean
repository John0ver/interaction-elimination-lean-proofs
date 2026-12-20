module

public import PaperMath.Common.BridgeViewPairEvent

/-! B.49. No added constraint on private observations. The stage count is exactly the increase in length. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw


section Prefix

variable {ι β T A E : Type*} (P : Rules ι β T A E)
  (a : A) (t : T) (e : E) (u : ℕ → β) (j : ℕ)
  (v : β) (K : History β) (r : Reads ι)

/-- The entire private read list at submission extends the list at opening,
including when paid symbols occur in between. -/
theorem extends_reads (n : ℕ) (H : History β) (o : Reads ι)
    (w : Stream ι) (x : ι → Bool)
    (h : (P.actualTrace a t e u j n H o).evaluate x w = some (.chosen v K r)) :
    ∃ l, r = o ++ l := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at h
  | succ n ih =>
    rw [Rules.actualTrace] at h
    split at h
    · contradiction
    cases ha : P.agent a H o with
    | query i =>
      simp only [ha] at h
      split at h
      · rw [QueryTree.evaluate] at h
        obtain ⟨l,hl⟩ := ih _ _ _ h
        exact ⟨_,hl.trans (List.append_assoc ..)⟩
      · contradiction
    | sendBit _ | takeExpertBit =>
      simp only [ha] at h
      split at h
      · exact ih _ _ _ h
      · contradiction
    | submit d =>
      simp only [ha] at h
      split at h
      · obtain ⟨_,_,ho⟩ := PrefixTrace.chosen.inj (Option.some.inj h)
        exact ⟨[],ho.symm.trans (List.append_nil _).symm⟩
      · split at h
        · exact ih _ _ _ h
        · contradiction
    | abandon | stall => simp [ha,QueryTree.evaluate] at h

end Prefix

section Actual

open Observation Observation.Experiment ViewTest.Opening

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (z : Sample A E ι) (j : Fin m)

variable (x : Word ι)

/-- Free success and the actual charge in the original event notation.
There is no additional restriction on the private continuation. -/
theorem actual_free :
    ∀ᵐ b ∂oneRun X z j x,
      (b ∈ good X z j x ↔ ∃ n r, (X.P.actualTrace z.1.1 (X.M.mulVec b.1) z.1.2
        (X.answer b.1) j.val n (old X z j x) (privateReads X z j x)).evaluate
          (observedBits b.1) b.2 = some (.chosen (X.answer b.1 j.val) (old X z j x) r)) ∧
      ∀ n r, (X.P.actualTrace z.1.1 (X.M.mulVec b.1) z.1.2 (X.answer b.1) j.val n
        (old X z j x) (privateReads X z j x)).evaluate (observedBits b.1) b.2 =
          some (.chosen (X.answer b.1 j.val) (old X z j x) r) →
        charge X z j x b = r.length - (privateReads X z j x).length := by
  filter_upwards [identification X z j x] with b hb
  refine ⟨hb.1.trans ⟨?_,?_⟩,?_⟩
  · rintro ⟨l,n,hn⟩
    exact ⟨n,_,hn⟩
  · rintro ⟨n,r,hr⟩
    obtain ⟨l,hl⟩ := extends_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
    subst r
    exact ⟨l,n,hr⟩
  · intro n r hr
    obtain ⟨l,hl⟩ := extends_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
    subst r
    exact (hb.2 l ⟨n,hr⟩).2

end Actual

end PairLaw
end ViewTest

end
end PaperMath.Bridge
