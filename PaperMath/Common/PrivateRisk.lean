module

public import PaperMath.Common.PrivateReflect
public import PaperMath.Common.PrivateLedger

/-! Exact preservation of all prefix success probabilities under silent simulation of a zero record. The stopped query history has the original law. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]

variable (X : Experiment ι ρ A E m)

theorem success_eq (hM : X.M = 0) (x : ι → ZMod 2) (j : ℕ) :
    (localExperiment X).G x j = old ⁻¹' X.G x j := by
  refine Set.Subset.antisymm ?_ (success X hM x j)
  rintro ⟨⟨z,⟨⟩⟩,w⟩ h
  obtain ⟨n,H,o,he,_⟩ := (localExperiment X).P.successTrace_witness
    _ _ _ _ ((z,()),w) h
  change (localExperiment X).P.finiteTrace z (X.M.mulVec x) () (X.answer x)
    j n w (observedBits x) = some (.chosen (X.answer x j) H o) at he
  rw [hM,Matrix.zero_mulVec] at he
  obtain ⟨k,L,hk⟩ := reflect (observedBits x) X.P 0 z (fun i => (X.stage i).val)
    (X.answer x) j n [] [] [] w rfl (Nat.zero_le _) (root _ _) he
  change (z,w) ∈ X.G x j
  rw [← X.solo_success hM]
  exact ⟨k,L,o,hk⟩

theorem risk_eq (hM : X.M = 0) (x : ι → ZMod 2) (j : ℕ) :
    (localExperiment X).μ.real ((localExperiment X).G x j)ᶜ = X.μ.real (X.G x j)ᶜ := by
  rw [success_eq X hM]
  exact (preserves X).measureReal_preimage (X.measurable_G x j).compl.nullMeasurableSet

theorem reads_eq (hM : X.M = 0) (C : X.Ledger) (h : Ends C) (x : ι → ZMod 2)
    (s : Set (Reads ι)) (hs : MeasurableSet (C.reads x ⁻¹' s)) :
    (localExperiment X).μ ((ledger C hM h).reads x ⁻¹' s) = X.μ (C.reads x ⁻¹' s) :=
  (preserves X).measure_preimage hs.nullMeasurableSet

end
end PaperMath.Bridge.Private
