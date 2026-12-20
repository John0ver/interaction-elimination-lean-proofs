module

public import PaperMath.Common.BridgeKernelFinal
public import PaperMath.Common.BridgeClasses

/-! B.8–B.9. The prefix counts in a completed block are exactly those of the final ledger, including later failures. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment


namespace Residual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (C : X.Ledger)
  (hend : ∀ x, ∀ᵐ z ∂X.μ, ∃ H, endpoint C x z H)
  (x : ι → ZMod 2) (j : Fin m)

include hend in
theorem exact_tally (D : ι → Bool) (hD : X.P.EndsAt j.val D) :
    ∀ᵐ z ∂X.μ, z ∈ X.G x j.val →
      tally D (C.reads x z) = tally D (successReads
        (X.P.successTrace (X.M.mulVec x) (X.answer x) j.val (observedBits x) z)) := by
  filter_upwards [hend x] with z hz
  intro zgood
  obtain ⟨n,H,o,he,ht⟩ := X.P.successTrace_witness _ _ _ _ z zgood
  obtain ⟨K,_,l,hl⟩ := hz
  have h1 := X.P.chosen_stable z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) j.val n
    (max n l) (le_max_left ..) [] [] z.2 (observedBits x) _ _ _ he
  have h2 := Path.stable _ _ _ _ _ _ _ _ _ _ _ _ hl (le_max_right n l)
  rw [ht,successReads]
  exact stage_count X.P z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) (observedBits x)
    (m-1) j.val D hD (max n l) [] [] z.2 (by omega) (by simp [completed]) h1 h2

include hend in
theorem exact_block (i : ι) (hi : (X.stage i).val = j.val) :
    ∀ᵐ z ∂X.μ, z ∈ X.G x j.val → C.queries x z i = X.calls x j.val z i := by
  apply exact_tally X C hend x j (fun k => decide (k = i))
  intro H k hh ha
  by_cases hk : k = i
  · subst k
    have h : (X.stage i).val = completed H := X.localQueries H i ha
    omega
  · simp [hk]

end Residual

end
end PaperMath.Bridge
