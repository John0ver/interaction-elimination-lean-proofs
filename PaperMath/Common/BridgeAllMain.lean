module

public import PaperMath.Common.BridgeFeasible
public import PaperMath.Common.BridgeProduct

/-! Theorem 3.1 for the infima in Definition 2.1. The same witnesses satisfy (3.1), (3.2), and their pointwise observation bounds. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees MeasureTheory
open scoped ENNReal
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m} {f : Profile ι}

namespace AllFees

/-- Same witness for the price and the observation cap, even on failure paths. -/
def realizes (W : Workflow ι ρ m) (k : Kind) (K N : ℝ) : Prop :=
  ∃ P : Admissible W, allowed P k ∧ P.value ≤ ENNReal.ofReal K ∧
    ∀ b x z, ∃ H, endpoint (P.C b) x z H ∧ (((P.C b).reads x z).length : ℝ) ≤ N

theorem realizes_initial {K N : ℝ} (hf : f ∈ (Limited.family W N).initial)
    (h : worst f ≤ K) : realizes W .initial K N := by
  obtain ⟨P,hp,hi⟩ := hf
  exact ⟨P.raw,hi,P.raw_value.trans_le (ENNReal.ofReal_le_ofReal h),hp⟩

theorem realizes_linear {K N : ℝ} (hf : f ∈ (Limited.family W N).linear)
    (h : worst f ≤ K) : realizes W .linear K N := by
  obtain ⟨P,hp,⟨Q⟩⟩ := hf
  exact ⟨P.raw,⟨P.rawLinear Q⟩,P.raw_value.trans_le (ENNReal.ofReal_le_ofReal h),hp⟩

theorem matched_iff (W : Workflow ι ρ m) :
    W.Matched ↔ 1/2 ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ 2 := by
  rw [Workflow.Matched,le_div_iff₀ W.γpos,div_le_iff₀ W.γpos]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,h₂⟩

theorem theorem_31 (W : Workflow ι ρ m)
    (hp : 1/2 ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ 2) (hr : W.Regime) :
    let N := Correction.hardCap (Fintype.card ι) W.L
    (small * W.γ * W.phi ≤ (cost W .ongoing).toReal ∧
     (cost W .ongoing).toReal ≤ (cost W .initial).toReal ∧
     (cost W .initial).toReal ≤ D2.feeConstant * W.γ * W.phi) ∧
    (small * W.γ * W.psi ≤ (cost W .linear).toReal ∧
     (cost W .linear).toReal ≤ D2.feeConstant * W.γ * W.psi) ∧
    realizes W .initial (D2.feeConstant * W.γ * W.phi) N ∧
    realizes W .linear (D2.feeConstant * W.γ * W.psi) N := by
  have hm := (matched_iff W).mpr hp
  obtain ⟨h₁,h₂,_⟩ := Bridge.theorem_31 W hm hr
  obtain ⟨⟨f,hf,hf'⟩,⟨g,hg,hg'⟩⟩ := Limited.bounded_main W hm hr
  dsimp only
  rw [(finite W .ongoing).2,(finite W .initial).2,(finite W .linear).2]
  exact ⟨h₁,h₂,realizes_initial hf hf',realizes_linear hg hg'⟩

end AllFees

end
end PaperMath.Bridge
