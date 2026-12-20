module

public import PaperMath.Common.RetainedTower

/-! B.30–B.32. The stage-posterior data used in M.1 are constructed
from the actual world/signature pairs and their threshold cells. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory SignatureCounting Interactive RetainedAccounting FiniteConditioning
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

abbrev D (ℓ : ℕ) (j : Fin m) (c : Short ℓ m × (ι → ZMod 2)) :=
  X.thresholdCell (threshold (countBound ℓ m)) j c.2 c.1.val

abbrev W (j : Fin m) := stageKnowledge (rowSpace X.M) X.stage j.val

theorem prefix_matches (ℓ : ℕ) (j : Fin m) (u : (ι → ZMod 2) × Short ℓ m) :
    ∀ i, (X.stage i).val < j.val → (prefixView X.stage j.val u).2 i = u.1 i := by
  intro i hi
  simp only [prefixView,hi,ite_true]

theorem retained_root (ℓ : ℕ) (j : Fin m) (u : (ι → ZMod 2) × Short ℓ m)
    (hu : 0 < retainedLaw (X.retained ℓ) u) :
    currentRestriction X.stage j.val u.1 ∈ X.D ℓ j (prefixView X.stage j.val u) :=
  X.thresholdCell_root _ j _ _ _ (X.prefix_matches ℓ j u) (X.retained_threshold ℓ u hu)

theorem admissible_posterior (ℓ : ℕ) (j : Fin m) (c : Short ℓ m × (ι → ZMod 2))
    (hc : 0 < marginal (retainedLaw (X.retained ℓ)) (prefixView X.stage j.val) c) :
    AdmissibleCell (X.W j) (X.D ℓ j c) := by
  refine ⟨?_,X.thresholdCell_saturated _ _ _ _⟩
  by_contra hn
  apply hc.not_ge
  apply Finset.sum_nonpos
  intro u _
  split_ifs with h
  · by_contra! hu
    have hmem := X.retained_root ℓ j u hu
    rw [h] at hmem
    exact hn ⟨_,hmem⟩
  · exact le_rfl

theorem conditional_root (ℓ : ℕ) (j : Fin m) (c : Short ℓ m × (ι → ZMod 2))
    (z : {i // (X.stage i).val = j.val} → ZMod 2)
    (hz : 0 < conditional (retainedLaw (X.retained ℓ)) (prefixView X.stage j.val)
      (fun u => currentRestriction X.stage j.val u.1) c z) :
    z ∈ X.D ℓ j c := by
  by_contra hn
  exact hz.ne' (conditional_supported (retainedLaw_nonneg _ (X.retained_nonneg ℓ))
    _ _ (X.D ℓ j) (X.retained_root ℓ j) c z hn)

theorem n_nonneg (ℓ : ℕ) (u : (ι → ZMod 2) × Short ℓ m)
    (_hu : 0 < retainedLaw (X.retained ℓ) u) (i : ι) : 0 ≤ X.n ℓ u i :=
  X.signedMean_nonneg _ _ _

theorem retained_separation {δ : ℝ} (hd : 0 < δ) (hrisk : X.Reliable δ)
    (hf : ∀ x, X.FiniteCalls x (m-1)) (ℓ : ℕ) (j : Fin m)
    (u : (ι → ZMod 2) × Short ℓ m) (hu : 0 < retainedLaw (X.retained ℓ) u)
    (b : {i // (X.stage i).val = j.val} → ZMod 2)
    (hb : b ∈ X.D ℓ j (prefixView X.stage j.val u)) (hne : b ≠ currentRestriction X.stage j.val u.1) :
    height (threshold (countBound ℓ m)) δ ≤
      ∑ i ∈ differingCoordinates (currentRestriction X.stage j.val u.1) b, X.n ℓ u i.val :=
  X.appendix_B24 hd hrisk (threshold_pos (bound_pos ℓ m)) j _ u.1 u.2.val
    (X.prefix_matches ℓ j u) (X.retained_threshold ℓ u hu) (hf u.1) b hb hne

variable {δ : ℝ}

theorem appendix_B30 (hd : 0 < δ) (hrisk : X.Reliable δ)
    (hf : ∀ x, X.FiniteCalls x (m-1)) (ℓ : ℕ) (hh : 0 < height (threshold (countBound ℓ m)) δ) :
    blockCertificateMean X.stage (retainedLaw (X.retained ℓ)) (X.D ℓ) ≤
      retainedCallMean (X.retained ℓ) (X.n ℓ) / height (threshold (countBound ℓ m)) δ :=
  blockCertificateMean_le_calls X.stage _ (retainedLaw_nonneg _ (X.retained_nonneg ℓ))
    (X.D ℓ) (X.n ℓ) hh (X.n_nonneg ℓ) (X.retained_separation hd hrisk hf ℓ)

theorem appendix_B31 (hd : 0 < δ) (hrisk : X.Reliable δ)
    (hf : ∀ x, X.FiniteCalls x (m-1)) (ℓ : ℕ) (hh : 0 < height (threshold (countBound ℓ m)) δ)
    (hm : 0 < eventMass (X.retained ℓ)) :
    workflowPhi X.M X.stage ≤ 4 * ((Fintype.card ι : ℝ) -
      (finiteEntropy (retainedLaw (X.retained ℓ)) -
        finiteEntropy (marginal (retainedLaw (X.retained ℓ)) Prod.snd)) / Real.log 2 +
      retainedCallMean (X.retained ℓ) (X.n ℓ) / height (threshold (countBound ℓ m)) δ) :=
  block_accounting X.stage _ (retainedLaw_nonneg _ (X.retained_nonneg ℓ)) (retainedLaw_sum _ hm)
    X.W (X.D ℓ) (X.admissible_posterior ℓ) (X.conditional_root ℓ)
    (X.n ℓ) hh (X.n_nonneg ℓ) (X.retained_separation hd hrisk hf ℓ)

theorem appendix_B32 (hd : 0 < δ) (hrisk : X.Reliable δ)
    (hf : ∀ x, X.FiniteCalls x (m-1)) (ℓ : ℕ) (hh : 0 < height (threshold (countBound ℓ m)) δ)
    (hm : 0 < eventMass (X.retained ℓ)) :
    workflowPhi X.M X.stage ≤ 4 * (Real.logb 2 (countBound ℓ m) +
      Real.logb 2 (1/eventMass (X.retained ℓ)) +
      retainedCallMean (X.retained ℓ) (X.n ℓ) / height (threshold (countBound ℓ m)) δ) :=
  RetainedAccounting.appendix_M1 X.stage _ (X.retained_nonneg ℓ) (X.retained_uniform ℓ) hm
    ((X.pairs ℓ).marginal_size _ (short_card ℓ m)) X.W (X.D ℓ)
    (X.admissible_posterior ℓ) (X.conditional_root ℓ)
    (X.n ℓ) hh (X.n_nonneg ℓ) (X.retained_separation hd hrisk hf ℓ)

end
end PaperMath.Observation.Experiment
