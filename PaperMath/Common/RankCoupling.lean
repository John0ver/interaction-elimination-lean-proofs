module

public import PaperMath.Common.RankSelection
public import PaperMath.Common.BridgeClasses

/-! J.44. Joint law of submitted values, private abandonment, termination and the stopped observation sequence under the rank label. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open scoped Classical
open RankLesson Solo Transcript Transcript.Protocol Bridge MeasureTheory
variable {ι ρ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E 1) (L : Label X.M)

abbrev StoppedData (ι : Type*) :=
  ℕ → Option (PrefixTrace ι (BlockAnswer ι)) × Option (Public ι × Reads ι)

def originalData (x : ι → ZMod 2) (z : Sample A E ι) : StoppedData ι := fun n =>
  (X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) 0 n z.2 (observedBits x),
   Path.stop (observedBits x) X.P z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) 0 n [] [] z.2)

def rankData (x : ι → ZMod 2) (z : Sample A E ι) : StoppedData ι := fun n =>
  ((run (X.teach L (L.Q.mulVec x)) z.1 (X.answer x) 0 n [] []).evaluate (observedBits x) z.2,
   Path.stop (observedBits x) X.P z.1.1 (L.D.mulVec (L.Q.mulVec x)) z.1.2
     (X.answer x) 0 n [] [] z.2)

/-- Equality holds on the original product probability space simultaneously
for all prefix lengths, even before taking an almost sure restriction. -/
theorem rank_data_eq (x : ι → ZMod 2) :
    X.rankData L x = X.originalData x := by
  funext z n
  rw [rankData,originalData,← L.teaches x,X.teach_trace L,L.decoded]

theorem rank_joint_law (x : ι → ZMod 2) (B : Set (StoppedData ι)) :
    X.μ (X.rankData L x ⁻¹' B) = X.μ (X.originalData x ⁻¹' B) := by
  rw [X.rank_data_eq L]

theorem rank_error (x : ι → ZMod 2) :
    X.μ.real {z | ¬ ∃ n H o, (X.rankData L x z n).1 =
      some (.chosen (X.answer x 0) H o)} = X.μ.real (X.G x 0)ᶜ := by
  change X.μ.real {z | ∃ n H o, (X.rankData L x z n).1 =
    some (.chosen (X.answer x 0) H o)}ᶜ = _
  simp only [rankData,← L.teaches x,X.teach_success L]

variable {X} (C : X.Ledger)

/-- This includes observations on paths ending in abandonment or failure. -/
theorem rank_ends (h : ∀ x, ∀ᵐ z ∂X.μ, ∃ H, endpoint C x z H)
    (x : ι → ZMod 2) :
    ∀ᵐ z ∂X.μ, ∃ n H, (X.rankData L x z n).2 = some (H,C.reads x z) := by
  rw [X.rank_data_eq L]
  filter_upwards [h x] with z hz
  obtain ⟨H,_,n,hn⟩ := hz
  exact ⟨n,H,hn⟩

end
end PaperMath.Observation.Experiment
