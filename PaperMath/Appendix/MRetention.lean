module

public import PaperMath.Appendix.B3

/-! M.4. Exact retained cost for the actual two random policy tapes, with
the same event as in the entropy argument. A signature in Short already
satisfies the length condition. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Transcript.Protocol SignatureCounting Interactive RetainedAccounting
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

def keptIndicator (ℓ : ℕ) (x : ι → ZMod 2) (s : Short ℓ m) : ℝ :=
  if threshold (countBound ℓ m) ≤ X.q x s.val then 1 else 0

theorem null_mean (x : ι → ZMod 2) (s : Word) (hq : X.q x s = 0) (i : ι) :
    X.signedMean x s i = 0 := by simp [signedMean,hq]

theorem prior_size (ι : Type*) [Fintype ι] :
    (Fintype.card (ι → ZMod 2):ℝ) = (2:ℝ)^Fintype.card ι := by
  simp [ZMod.card]

theorem event_probability (ℓ : ℕ) :
    eventMass (X.retained ℓ) =
      (∑ x, X.μ.real (X.kept ℓ x)) / (2:ℝ)^Fintype.card ι := by
  simp_rw [X.kept_mass]
  rw [← prior_size,retained,Pairs.joint_mass]

theorem retained_atom (ℓ : ℕ) (x : ι → ZMod 2) (s : Short ℓ m) :
    X.retained ℓ (x,s) true =
      X.keptIndicator ℓ x s * X.q x s.val / (2:ℝ)^Fintype.card ι := by
  rw [← prior_size]
  change ((if threshold (countBound ℓ m) ≤ X.q x s.val then X.q x s.val else 0) /
    Fintype.card (ι → ZMod 2)) = _
  unfold keptIndicator
  split <;> simp

def labelledCharge (ℓ : ℕ) :=
  ((2:ℝ)^Fintype.card ι)⁻¹ / eventMass (X.retained ℓ) *
    ∑ x, ∑ s : Short ℓ m, X.keptIndicator ℓ x s * X.q x s.val * ∑ i, X.signedMean x s.val i

theorem retained_expansion (ℓ : ℕ) :
    retainedCallMean (X.retained ℓ) (X.n ℓ) = X.labelledCharge ℓ := by
  rw [retainedCallMean_eq,Fintype.sum_prod_type]
  simp only [X.retained_atom,n,div_mul_eq_mul_div,← Finset.sum_div]
  unfold labelledCharge
  simp only [div_eq_mul_inv]
  ring

namespace Ledger
variable {X} (C : X.Ledger) {w γ K δ : ℝ}

theorem appendix_M4 (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (ℓ : ℕ) :
    let g := eventMass (X.retained ℓ)
    let B := retainedCallMean (X.retained ℓ) (X.n ℓ)
    B = X.labelledCharge ℓ ∧
    X.labelledCharge ℓ =
      ((∑ x, ∫ z in X.kept ℓ x, ∑ i, (C.queries x z i : ℝ) ∂X.μ) /
        (2:ℝ)^Fintype.card ι) / g ∧ B ≤ K/(g*w) := by
  intro g B
  refine ⟨X.retained_expansion ℓ,?_,C.appendix_B29 hw hg hK ℓ⟩
  rw [← X.retained_expansion,← prior_size]
  exact C.tower ℓ (C.queries_integrable hw hg.le hK)

theorem posterior_application (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hrisk : X.Reliable δ) (ℓ : ℕ)
    (hh : 0 < height (threshold (countBound ℓ m)) δ)
    (hm : 0 < eventMass (X.retained ℓ)) :
    workflowPhi X.M X.stage ≤ 4 * (Real.logb 2 (countBound ℓ m) +
      Real.logb 2 (1/eventMass (X.retained ℓ)) +
      (K/(eventMass (X.retained ℓ)*w)) / height (threshold (countBound ℓ m)) δ) := by
  have hf (x) := C.prefix_integrable hw hg.le hK x (m-1) le_rfl
  apply (X.appendix_B32 hd hrisk hf ℓ hh hm).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (C.appendix_M4 hw hg hK ℓ).2.2 hh.le))
    (by norm_num)

end Ledger
end
end PaperMath.Observation.Experiment
