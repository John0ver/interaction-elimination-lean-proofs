module

public import PaperMath.Common.BridgeReportEstimator

/-! H.6–H.7. Clip any countable binary word to a finite collection without increasing the prefix-code length. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report


abbrev Archive := Finset (List Bool)
abbrev Shelf (K : Archive) := ↥(insert ([] : List Bool) K)

/-- Preserve each listed word and coalesce all others with the empty word.
Thus clipping cannot increase the expected length. -/
def keep (K : Archive) (B : List Bool) : Shelf K :=
  if h : B ∈ K then ⟨B,Finset.mem_insert_of_mem h⟩ else ⟨[],Finset.mem_insert_self ..⟩

theorem keep_mem (K : Archive) {B : List Bool} (h : B ∈ K) :
    (keep K B).val = B := by simp [keep,h]

theorem keep_le (K : Archive) (B : List Bool) :
    (keep K B).val.length ≤ B.length := by
  by_cases h : B ∈ K <;> simp [keep,h]

def clipped (A : Type*) [MeasurableSpace A] (m : ℕ) (K : Archive) :
    Statistic A m (Shelf K) where
  read _ _ B := keep K B
  fibers _ B u := by by_cases h : keep K B = u <;> simp [h]

variable {Ω : Type*} [Fintype Ω]

theorem shelf_entropy (K : Archive) (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (g : Ω → Shelf K) :
    finiteEntropy (marginal p g) ≤
      (2 * (∑ x, p x * (g x).val.length) + 1) * Real.log 2 := by
  let w := fun x => (g x).val
  have h := entropy_eq_of_fibers p g (label w) (fun x y => by
    rw [label_eq]
    exact Subtype.ext_iff)
  exact h.le.trans (appendix_B39 w p hp hs)

end Report

end
end PaperMath.Bridge
