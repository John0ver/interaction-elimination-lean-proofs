module

public import PaperMath.Common.ViewSplit

/-! B.42–B.46 in natural-log units. On a slice of the public randomness,
E denotes complete success and Q the possibly larger law at opening.
The raw word and prior truth recover the starting view on E only. -/
@[expose] public section
namespace PaperMath.TranscriptEntropy
noncomputable section
open FiniteConditioning
open scoped Classical
variable {Ω α β κ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype κ]
  {p q : Ω → ℝ}

open RetainedAccounting
variable {ι : Type*} [Fintype ι] {m : ℕ}
local instance (stage : ι → Fin m) (j : Fin m) :
    DecidableEq {i // (stage i).val = j.val} := Classical.decEq _

def totalViewEntropy (stage : ι → Fin m) (Q : Fin m → (ι → ZMod 2) → ℝ)
    (V : Fin m → (ι → ZMod 2) → α) : ℝ :=
  ∑ j, weighted (Q j) (V j) (currentRestriction stage j.val)

theorem appendix_B43 (stage : ι → Fin m) (T : (ι → ZMod 2) → List Bool)
    (s : (ι → ZMod 2) → ℝ) (hs : ∀ x, 0 ≤ s x)
    (Q : Fin m → (ι → ZMod 2) → ℝ) (V : Fin m → (ι → ZMod 2) → α)
    (hr : ∀ j x, s x ≤ Q j x)
    (hd : ∀ j : Fin m, ∃ d : ↥(codes T) × (ι → ZMod 2) → α, ∀ x, 0 < s x → d (shown stage T j.val x) = V j x) :
    finiteEntropy s - finiteEntropy (marginal s (label T)) ≤ totalViewEntropy stage Q V := by
  rw [← chain_slice stage T s hs]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨d,h⟩ := hd j
  exact weighted_refinement hs (hr j) _ _ _ d h

theorem appendix_B46 (stage : ι → Fin m) (T : (ι → ZMod 2) → List Bool)
    (p : (ι → ZMod 2) → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hunif : ∀ x, p x = 1 / (Fintype.card (ι → ZMod 2):ℝ)) (E : (ι → ZMod 2) → Bool)
    (Q : Fin m → (ι → ZMod 2) → ℝ) (V : Fin m → (ι → ZMod 2) → α)
    (hr : ∀ j x, cut p E true x ≤ Q j x)
    (hd : ∀ j : Fin m, ∃ d : ↥(codes T) × (ι → ZMod 2) → α, ∀ x, 0 < cut p E true x → d (shown stage T j.val x) = V j x) :
    ((1 - ∑ x, cut p E false x) * Fintype.card ι - 2 * (∑ x, p x * (T x).length) - 2) *
      Real.log 2 ≤ totalViewEntropy stage Q V := by
  have hn : 0 < (Fintype.card (ι → ZMod 2) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := entropy_ge_neg_log_bound p hp hs
    (show 0 < 1/(Fintype.card (ι → ZMod 2):ℝ) by positivity) (fun x => (hunif x).le)
  rw [one_div,Real.log_inv,neg_neg,log_card_binaryWords] at h
  have h' := (appendix_B45 hp hs (label T) E).trans
    (appendix_B43 stage T _ (cut_nonneg hp E true) Q V hr hd)
  rw [log_card_binaryWords] at h'
  linarith only [h,h',appendix_B39 T p hp hs]

end
end PaperMath.TranscriptEntropy
