module

public import PaperMath.Common.BridgeSelection

/-! B.20, B.29 and B.35. The actual survival event gives the same conditional call mean. A failed execution carries no successful signature mass. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol MeasureTheory Filter Observation Observation.Experiment SignatureCounting Interactive RetainedAccounting
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

namespace Selection

variable (x : ι → ZMod 2) (ℓ : ℕ) (C : X.Ledger)

/-- A failed execution has the separate dummy value. -/
def tag (z : Sample A E ι) : Option Word :=
  if h : ∃ s, z ∈ X.signed x (m-1) s then some h.choose else none

theorem tag_iff (z : Sample A E ι) (s : Word) :
    tag X x z = some s ↔ z ∈ X.signed x (m-1) s := by
  rw [tag]
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,unique_word X x h.choose_spec⟩
  · rename_i h
    exact ⟨by simp,fun hs => (h ⟨s,hs⟩).elim⟩

theorem failed (z : Sample A E ι) : tag X x z = none ↔ z ∉ X.G x (m-1) := by
  constructor
  · intro h hz
    obtain ⟨n,H,o,he,_⟩ := X.P.successTrace_witness _ _ _ _ z hz
    have hs := (tag_iff X x z (signature (H ++ [.submitted (X.answer x (m-1))]))).mpr
      ⟨n,H,o,he,rfl⟩
    rw [h] at hs
    contradiction
  · intro hz
    cases h : tag X x z with
    | none => rfl
    | some s => exact (hz (X.signed_subset _ _ _ ((tag_iff X x z s).mp h))).elim

theorem tag_mass (o : Option Word) :
    X.μ.real (X.G x (m-1) ∩ {z | tag X x z = o}) = o.elim 0 (X.q x) := by
  cases o with
  | none =>
    have he : X.G x (m-1) ∩ {z | tag X x z = none} = ∅ := by
      ext z
      simp [failed]
    rw [he]
    simp
  | some s =>
    have he : X.G x (m-1) ∩ {z | tag X x z = some s} = X.signed x (m-1) s := by
      ext z
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,tag_iff]
      exact and_iff_right_of_imp (fun hs => X.signed_subset _ _ _ hs)
    rw [he]
    rfl

theorem appendix_B29 {w γ K : ℝ} (hm : 0 < m)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) :
    retainedCallMean (X.retained ℓ) (X.n ℓ) =
      ((∑ q, ∫ z in actual X q ℓ C, ∑ i, (C.queries q z i : ℝ) ∂X.μ) /
        Fintype.card (ι → ZMod 2)) / eventMass (X.retained ℓ) ∧
    retainedCallMean (X.retained ℓ) (X.n ℓ) ≤ K / (eventMass (X.retained ℓ) * w) := by
  refine ⟨?_,C.appendix_B29 hw hg hK ℓ⟩
  rw [C.tower ℓ (C.queries_integrable hw hg.le hK)]
  congr 2
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Measure.restrict_congr_set (appendix_B20 X q ℓ C hm)]

end Selection

end
end PaperMath.Bridge
