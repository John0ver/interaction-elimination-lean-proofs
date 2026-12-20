module

public import PaperMath.Common.BridgeFiniteModel

/-! Definition 2.1. The actual infima over all reliable almost surely terminating experiments, with no integrability assumption. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees MeasureTheory
open scoped ENNReal
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m} {f : Profile ι}

namespace AllFees

inductive Kind | ongoing | initial | linear

def profiles (W : Workflow ι ρ m) : Kind → Set (Profile ι)
  | .ongoing => (classes W).ongoing
  | .initial => (classes W).initial
  | .linear => (classes W).linear

def allowed (P : Admissible W) : Kind → Prop
  | .ongoing => True
  | .initial => P.initial
  | .linear => Nonempty P.Linear

def cost (W : Workflow ι ρ m) (k : Kind) : ℝ≥0∞ :=
  ⨅ P : Admissible W, ⨅ _ : allowed P k, P.value

theorem from_admissible {k : Kind} {P : Admissible W} (hp : allowed P k)
    (hf : P.value ≠ ∞) : P.profile ∈ profiles W k := by
  cases k with
  | ongoing => exact ⟨P.finiteModel hf⟩
  | initial => exact ⟨P.finiteModel hf,hp⟩
  | linear =>
    obtain ⟨Q⟩ := (show Nonempty P.Linear from hp)
    exact ⟨P.finiteModel hf,⟨P.finiteLinear hf Q⟩⟩

theorem to_admissible {k : Kind} (h : f ∈ profiles W k) :
    ∃ P : Model W f, allowed P.raw k := by
  cases k with
  | ongoing => obtain ⟨P⟩ := h; exact ⟨P,trivial⟩
  | initial => obtain ⟨P,hp⟩ := h; exact ⟨P,hp⟩
  | linear => obtain ⟨P,⟨Q⟩⟩ := h; exact ⟨P,⟨P.rawLinear Q⟩⟩

theorem nonneg {k : Kind} (h : f ∈ profiles W k) : 0 ≤ worst f :=
  (to_admissible h).choose.worst_nonneg

theorem below {k : Kind} (h : f ∈ profiles W k) :
    cost W k ≤ ENNReal.ofReal (worst f) := by
  obtain ⟨P,hp⟩ := to_admissible h
  exact (iInf_le_of_le P.raw (iInf_le _ hp)).trans_eq P.raw_value

theorem equality {k : Kind} (hne : (profiles W k).Nonempty) :
    cost W k = ENNReal.ofReal (Fees.optimum (profiles W k)) := by
  obtain ⟨f,hf⟩ := hne
  have hfin := ne_of_lt ((below hf).trans_lt ENNReal.ofReal_lt_top)
  apply le_antisymm
  · rw [ENNReal.le_ofReal_iff_toReal_le hfin (Fees.lower ⟨f,hf⟩ (fun _ => nonneg))]
    refine Fees.lower ⟨f,hf⟩ fun g hg => ?_
    exact (ENNReal.le_ofReal_iff_toReal_le hfin (nonneg hg)).mp (below hg)
  · refine le_iInf fun P => le_iInf fun hp => ?_
    by_cases h : P.value = ∞
    · rw [h]; exact le_top
    · rw [P.value_ofReal h]
      exact ENNReal.ofReal_le_ofReal (Fees.upper (fun _ => nonneg) (from_admissible hp h))

theorem three (h : (classes W).linear.Nonempty) :
    cost W .ongoing = ENNReal.ofReal (classes W).ad ∧
    cost W .initial = ENNReal.ofReal (classes W).pre ∧
    cost W .linear = ENNReal.ofReal (classes W).lin := by
  have hi := h.mono (classes W).linear_initial
  exact ⟨equality (k := .ongoing) (hi.mono (classes W).initial_ongoing),
    equality (k := .initial) hi,equality (k := .linear) h⟩

end AllFees

end
end PaperMath.Bridge
