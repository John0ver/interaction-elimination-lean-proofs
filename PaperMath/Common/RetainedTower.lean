module

public import PaperMath.Common.SignedMeans
public import PaperMath.Common.ShortRetention

/-! B.29. Finite disjoint unions over the actual retained signatures
reconstruct the integral of the actual paid query counts on that event. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Filter Transcript.Protocol SignatureCounting Interactive RetainedAccounting
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

def atom (ℓ : ℕ) (x : ι → ZMod 2) (s : Short ℓ m) : Set (Sample A E ι) :=
  if threshold (countBound ℓ m) ≤ X.q x s.val then X.signed x (m-1) s.val else ∅

def kept (ℓ : ℕ) (x : ι → ZMod 2) : Set (Sample A E ι) := ⋃ s, X.atom ℓ x s

def n (ℓ : ℕ) (u : (ι → ZMod 2) × Short ℓ m) : ι → ℝ := X.signedMean u.1 u.2.val

theorem atom_measurable (ℓ : ℕ) (x : ι → ZMod 2) (s : Short ℓ m) :
    MeasurableSet (X.atom ℓ x s) := by
  unfold atom
  split_ifs
  · exact X.measurable_signed x _ _
  · exact MeasurableSet.empty

theorem atom_subset (ℓ : ℕ) (x : ι → ZMod 2) (s : Short ℓ m) :
    X.atom ℓ x s ⊆ X.signed x (m-1) s.val := by
  unfold atom
  split_ifs <;> simp

theorem atom_disjoint (ℓ : ℕ) (x : ι → ZMod 2) :
    Pairwise (fun s t => Disjoint (X.atom ℓ x s) (X.atom ℓ x t)) := by
  intro s t h
  exact Disjoint.mono (X.atom_subset _ _ _) (X.atom_subset _ _ _)
    (X.signed_disjoint _ _ (fun he => h (Subtype.ext he)))

theorem kept_mass (ℓ : ℕ) (x : ι → ZMod 2) :
    X.μ.real (X.kept ℓ x) = (X.pairs ℓ).total (threshold (countBound ℓ m)) x := by
  rw [kept,measureReal_iUnion_fintype (X.atom_disjoint ℓ x) (X.atom_measurable ℓ x)]
  apply Finset.sum_congr rfl
  intro s _
  change X.μ.real (X.atom ℓ x s) =
    if threshold (countBound ℓ m) ≤ X.q x s.val then X.q x s.val else 0
  unfold atom
  split_ifs
  · rfl
  · simp

namespace Ledger
variable {X} (C : X.Ledger)

theorem atom_identity (ℓ : ℕ) (x : ι → ZMod 2) (s : Short ℓ m) (i : ι) :
    X.retained ℓ (x,s) true * X.n ℓ (x,s) i =
      (∫ z in X.atom ℓ x s, (C.queries x z i : ℝ) ∂X.μ) /
        Fintype.card (ι → ZMod 2) := by
  change ((if threshold (countBound ℓ m) ≤ X.q x s.val then X.q x s.val else 0) /
    Fintype.card (ι → ZMod 2)) * X.signedMean x s.val i = _
  rw [C.actual_signedMean]
  unfold atom
  split_ifs with h
  · have hq := (threshold_pos (bound_pos ℓ m)).trans_le h
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hq.ne']
  · simp

theorem tower_coordinate (ℓ : ℕ) (x : ι → ZMod 2) (i : ι)
    (hf : Integrable (fun z => (C.queries x z i : ℝ)) X.μ) :
    (∑ s : Short ℓ m, X.retained ℓ (x,s) true * X.n ℓ (x,s) i) =
      (∫ z in X.kept ℓ x, (C.queries x z i : ℝ) ∂X.μ) /
        Fintype.card (ι → ZMod 2) := by
  simp_rw [C.atom_identity]
  rw [kept,integral_iUnion_fintype (X.atom_measurable ℓ x)
    (X.atom_disjoint ℓ x) (fun _ => hf.integrableOn),Finset.sum_div]

theorem tower_world (ℓ : ℕ) (x : ι → ZMod 2)
    (hf : ∀ i, Integrable (fun z => (C.queries x z i : ℝ)) X.μ) :
    (∑ s : Short ℓ m, X.retained ℓ (x,s) true * ∑ i, X.n ℓ (x,s) i) =
      (∫ z in X.kept ℓ x, ∑ i, (C.queries x z i : ℝ) ∂X.μ) /
        Fintype.card (ι → ZMod 2) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,integral_finsetSum _ (fun i _ => (hf i).integrableOn.integrable),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => C.tower_coordinate ℓ x i (hf i)

theorem tower (ℓ : ℕ) (hf : ∀ x i, Integrable (fun z => (C.queries x z i : ℝ)) X.μ) :
    retainedCallMean (X.retained ℓ) (X.n ℓ) =
      ((∑ x, ∫ z in X.kept ℓ x, ∑ i, (C.queries x z i : ℝ) ∂X.μ) /
        Fintype.card (ι → ZMod 2)) / eventMass (X.retained ℓ) := by
  rw [retainedCallMean_eq,Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => C.tower_world ℓ x (hf x)

theorem appendix_B29 {w γ K : ℝ} (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (ℓ : ℕ) :
    retainedCallMean (X.retained ℓ) (X.n ℓ) ≤ K / (eventMass (X.retained ℓ) * w) := by
  have hf := C.queries_integrable hw hg.le hK
  have hn : 0 < (Fintype.card (ι → ZMod 2) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [C.tower ℓ hf, show K / (eventMass (X.retained ℓ) * w) =
      K / w / eventMass (X.retained ℓ) by simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  apply div_le_div_of_nonneg_right _ (eventMass_nonneg _ (X.retained_nonneg ℓ))
  rw [div_le_iff₀ hn]
  calc
    _ ≤ ∑ _x : ι → ZMod 2, K / w := by
      apply Finset.sum_le_sum
      intro x _
      apply (setIntegral_le_integral (integrable_finsetSum _ (fun i _ => hf x i))
        (Eventually.of_forall fun z => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans
      rw [integral_finsetSum _ (fun i _ => hf x i)]
      exact C.meanQueries_le hw hg hK x
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

end Ledger
end
end PaperMath.Observation.Experiment
