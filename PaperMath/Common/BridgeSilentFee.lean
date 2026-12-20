module

public import PaperMath.Common.BridgeMajority
public import PaperMath.Common.NoLessonFees

/-! F.2. Lower and upper bounds for the infimum with zero linear labels and zero paid length. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol MeasureTheory


namespace Baseline

variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

/-- The rank-zero case of E.1 with zero paid length almost surely.
Private abandonment is unrestricted. -/
def silent : Set (Profile ι) :=
  {f | ∃ P : Model W f, ∃ Q : P.Linear, rowSpace Q.S = ⊥ ∧
    ∀ b x, ∀ᵐ z ∂(P.X b).μ, (P.C b).paid x z = 0}

theorem silent_fee (hp : W.Matched)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    W.γ / (4 * Real.log 7) * Fintype.card ι ≤ optimum (silent W) ∧
      optimum (silent W) ≤ 112 * W.γ * Fintype.card ι := by
  have hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L := by
    linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)]
  have hf : ∀ f ∈ silent W, W.γ / (4 * Real.log 7) * Fintype.card ι ≤ worst f := by
    rintro f ⟨P,Q,hq,_⟩
    exact (P.linearView Q false).zero_lower hq hp.1 hl
  let n := BoundedBlock.samples (Fintype.card ι) W.δ
  let A := (Majority.lesson W n).policy
  obtain ⟨hs,_,hu⟩ := Majority.witness W hp.2 hL
  have hA : A.fees ∈ silent W := by
    refine ⟨A.model hs,A.linearModel hs (Majority.empty W n),le_bot_iff.mp ?_,?_⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,_⟩
      exact Empty.elim i
    · intro b x
      exact Filter.Eventually.of_forall fun z => by
        obtain ⟨H,hh,he⟩ := A.last_word b x z
        change (A.C b).paid x z = 0
        rw [← hh.1,← paidWord_length,he,A.size]
        rfl
  exact ⟨Fees.lower ⟨_,hA⟩ hf,(Fees.upper hf hA).trans ((worst_le _).mpr hu)⟩

end Baseline

end
end PaperMath.Bridge
