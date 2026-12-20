module

public import PaperMath.Common.BridgeViewActualSlice

/-! B.42–B.46 in bits, using the same actual posteriors as the continuation tests. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy FiniteConditioning
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (z : Sample A E ι) (j : Fin m) (x : Word ι)

local instance (stage : ι → Fin m) (l : Fin m) :
    DecidableEq {i // (stage i).val = l.val} := Classical.decEq _

theorem slice_entropy (hb : stageWidth X.stage j ≤ 4) :
    (slice X z j x hb).entropy =
      finiteEntropy (conditional prior (key X z j)
        (currentRestriction X.stage j.val) (key X z j x)) / Real.log 2 := by
  have h (t u : Fintype (Root X.stage j)) (p q : Root X.stage j → ℝ)
      (hp : p = q) : @finiteEntropy _ t p = @finiteEntropy _ u q := by
    rw [Subsingleton.elim t u,hp]
  unfold Slice.entropy
  exact congrArg (fun t => t / Real.log 2)
    (h _ _ _ _ (law_dist (key X z j) x (currentRestriction X.stage j.val)))

theorem weighted_entropy (hb : stageWidth X.stage j ≤ 4) :
    weighted (weight X z j) (key X z j) (currentRestriction X.stage j.val) =
      (∑ y, weight X z j y * (slice X z j y hb).entropy) * Real.log 2 := by
  unfold weighted
  rw [marginal_expect (weight X z j) (key X z j)
    (fun c => finiteEntropy (conditional (weight X z j) (key X z j)
      (currentRestriction X.stage j.val) c)),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : (arrival X z y j.val).isSome = true
  · have hp (u) (hu : key X z j u = key X z j y) : weight X z j u = prior u := by
      rw [weight,((key_eq X z j u y).mp hu).2,ite_eq_left h]
    rw [conditional_same _ y _ hp,slice_entropy,mul_assoc,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  · simp [weight,h]

/-- The conditional entropy in bits of the actual current answer at
a realized starting view. Only reached views carry weight. -/
def bits (hb : stageWidth X.stage j ≤ 4) := weight X z j x * (slice X z j x hb).entropy

theorem starting_entropy (hb : ∀ j, stageWidth X.stage j ≤ 4) :
    (1 - ∑ x, cut prior (full X z) false x) * Fintype.card ι -
      2 * (∑ x, prior x * (raw X z x).length) - 2 ≤
      ∑ j, ∑ x, bits X z j x (hb j) := by
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  apply (entropy_budget X z).trans_eq
  unfold totalViewEntropy
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => weighted_entropy X z j (hb j)

theorem posterior_support (hb : stageWidth X.stage j ≤ 4) :
    ∀ᵐ y ∂(slice X z j x hb).μ, X.earlier j y = X.earlier j x ∧
      arrival X z y j.val = arrival X z x j.val :=
  (supported (key X z j) x).mono fun y hy => (key_eq X z j y x).mp hy

end Opening
end ViewTest

end
end PaperMath.Bridge
