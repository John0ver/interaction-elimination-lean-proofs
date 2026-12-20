module

public import PaperMath.Common.SensorSignature

/-! B.20–B.33. Retain actual pairs of worlds and signatures. Charge every differing test to its support before applying conditional Jensen and the geometric bound. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}

section
open Transcript.Protocol SignatureCounting FiniteConditioning
namespace Experiment
variable [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)

abbrev compatibility (j : Fin m) (a : ι → ZMod 2) (s : Word) :=
  X.P.alpha X.privateE (X.answer a) j.val s

theorem compatibility_congr (j : Fin m) (a a' : ι → ZMod 2) (s : Word)
    (ha : ∀ i, (X.stage i).val < j.val → a i = a' i) :
    X.compatibility j a s = X.compatibility j a' s :=
  X.P.alpha_previous X.privateE (X.answer a) (X.answer a') j.val
    (earlier_answers X.stage X.u a a' j.val ha) s

theorem q_le_compatibility (j : Fin m) (x : ι → ZMod 2) (s : Word) :
    X.q x s ≤ X.compatibility j x s (X.M.mulVec x) :=
  X.P.q_le_alpha X.privateA X.privateE X.nonnegative X.le_one _ _ _ _ (by omega) _ _

def thresholdCell (η : ℝ) (j : Fin m) (a : ι → ZMod 2) (s : Word) :=
  recordCell X.M X.stage j a (fun t => η ≤ X.compatibility j a s t)

theorem thresholdCell_saturated (η : ℝ) (j : Fin m) (a : ι → ZMod 2) (s : Word) :
    Saturated (X.thresholdCell η j a s)
      (orthogonal (stageKnowledge (rowSpace X.M) X.stage j.val)) :=
  recordCell_saturated X.M X.stage j a _

theorem thresholdCell_root (η : ℝ) (j : Fin m) (a x : ι → ZMod 2) (s : Word)
    (ha : ∀ i, (X.stage i).val < j.val → a i = x i) (hq : η ≤ X.q x s) :
    currentRestriction X.stage j.val x ∈ X.thresholdCell η j a s := by
  refine ⟨x,ha,rfl,?_⟩
  rw [X.compatibility_congr j a x s ha]
  exact hq.trans (X.q_le_compatibility j x s)

end Experiment
end

section
open MeasureTheory Filter Transcript.Protocol SignatureCounting Interactive
namespace Experiment
variable [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)

/-- Conditional on full success with exactly the given signature.
The value at a zero-probability signature is unused. -/
def signedMean (x : ι → ZMod 2) (s : Word) (i : ι) : ℝ :=
  (∫ z in X.signed x (m-1) s, (X.calls x (m-1) z i : ℝ) ∂X.μ) / X.q x s

theorem signedMean_nonneg (x : ι → ZMod 2) (s : Word) (i : ι) :
    0 ≤ X.signedMean x s i :=
  div_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _)) (X.q_nonneg x s)

theorem Ledger.actual_signedMean {X : Experiment ι ρ I A E m} (C : X.Ledger)
    (x : ι → ZMod 2) (s : Word) (i : ι) :
    X.signedMean x s i =
      (∫ z in X.signed x (m-1) s, (C.queries x z i : ℝ) ∂X.μ) / X.q x s := by
  unfold signedMean
  congr 1
  apply setIntegral_congr_ae (X.measurable_signed x (m-1) s)
  filter_upwards [C.records x] with z hz
  rintro ⟨n,H,obs,he,_⟩
  have ht := X.P.successTrace_eq _ _ _ _ z n H obs he
  have hobs := ((hz (m-1) le_rfl n H obs he).2 rfl).1
  simp [calls,spread,Rules.successCalls,ht,successReads,queries,hobs]

theorem signed_sum (x : ι → ZMod 2) (s : Word) (hf : X.FiniteCalls x (m-1))
    (D : Finset ι) :
    (∫ z in X.signed x (m-1) s, ((∑ i ∈ D, X.calls x (m-1) z i : ℕ) : ℝ) ∂X.μ) /
      X.q x s = ∑ i ∈ D, X.signedMean x s i := by
  simp only [Nat.cast_sum,signedMean]
  rw [integral_finsetSum _ (fun i _ => (hf i).integrableOn.integrable), Finset.sum_div]

theorem signed_jensen (x : ι → ZMod 2) (s : Word) (hf : X.FiniteCalls x (m-1))
    (hq : 0 < X.q x s) (D : Finset ι) :
    X.q x s * Real.exp (-(Real.log 7) * ∑ i ∈ D, X.signedMean x s i) ≤
      ∫ z in X.signed x (m-1) s, (1/7:ℝ) ^ (∑ i ∈ D, X.calls x (m-1) z i) ∂X.μ := by
  rw [← X.signed_sum x s hf D]
  exact conditional_jensen (Finset.measurable_sum D (fun i _ => X.measurable_calls x (m-1) i))
    _ (X.sum_count_integrable x (m-1) hf D).integrableOn hq

/-- B.23, also valid with threshold one for the deterministic prefix. -/
theorem appendix_B23 {δ η : ℝ} (hrisk : X.Reliable δ) (hη : 0 ≤ η)
    (j : Fin m) (a x : ι → ZMod 2) (s : Word)
    (ha : ∀ i, (X.stage i).val < j.val → a i = x i)
    (hq : 0 < X.q x s) (hf : X.FiniteCalls x (m-1))
    (b : {i // (X.stage i).val = j.val} → ZMod 2) (hb : b ∈ X.thresholdCell η j a s)
    (hne : b ≠ currentRestriction X.stage j.val x) :
    η * (X.q x s * Real.exp (-(Real.log 7) *
      ∑ i ∈ differingCoordinates (currentRestriction X.stage j.val x) b, X.signedMean x s i.val)) ≤ δ := by
  obtain ⟨y,hy,rfl,hy'⟩ := hb
  rw [X.compatibility_congr j a x s ha] at hy'
  have hprev := fun i hi => (ha i hi).symm.trans (hy i hi)
  have hdiff := exists_difference X.stage j x y hne
  obtain ⟨i,hi,hne'⟩ := hdiff
  have ha' : X.answer x j.val ≠ X.answer y j.val :=
    fun he => hne' ((blockAnswer_eq_iff X.stage X.u x y j.val).mp he i hi)
  obtain ⟨hc,hD⟩ := X.P.local_difference _ X.localQueries j.val (X.data x) (X.data y)
    (X.key_prev hprev)
  have hraw := X.P.signed_comparison X.privateA X.privateE X.nonnegative X.le_one
    X.measurable (X.M.mulVec x) (X.M.mulVec y) (X.answer x) (X.answer y)
    (m-1) j.val (by omega) (X.data x) (X.data y) _ s
    (earlier_answers X.stage X.u x y j.val hprev) ha' hc hD X.low X.high
  have h := (mul_le_mul_of_nonneg_left (X.discount x y (m-1) j.val (X.signed x (m-1) s))
    (hη.trans hy')).trans (hraw.trans (hrisk y))
  rw [sum_current_difference X.stage j x y (X.signedMean x s)]
  apply le_trans _ h
  exact mul_le_mul hy' (X.signed_jensen x s hf hq _) (mul_nonneg hq.le (Real.exp_pos _).le)
    (hη.trans hy')

theorem appendix_B24 {δ η : ℝ} (hd : 0 < δ) (hrisk : X.Reliable δ) (hη : 0 < η)
    (j : Fin m) (a x : ι → ZMod 2) (s : Word)
    (ha : ∀ i, (X.stage i).val < j.val → a i = x i)
    (hq : η ≤ X.q x s) (hf : X.FiniteCalls x (m-1))
    (b : {i // (X.stage i).val = j.val} → ZMod 2) (hb : b ∈ X.thresholdCell η j a s)
    (hne : b ≠ currentRestriction X.stage j.val x) :
    height η δ ≤ ∑ i ∈ differingCoordinates (currentRestriction X.stage j.val x) b,
      X.signedMean x s i.val :=
  height_le_sum hη hd hq
    (X.appendix_B23 hrisk hη.le j a x s ha (hη.trans_le hq) hf b hb hne)

end Experiment
end

open Observation.Experiment (Short markerOnly short_card)

section
namespace Experiment
open MeasureTheory Filter Transcript.Protocol SignatureCounting Interactive RetainedAccounting
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ I A E m)

def shortEvent (x : ι → ZMod 2) (ℓ : ℕ) : Set (Sample A E I) :=
  ⋃ s : Short ℓ m, X.signed x (m-1) s.val

theorem short_measurable (x : ι → ZMod 2) (ℓ : ℕ) :
    MeasurableSet (X.shortEvent x ℓ) :=
  MeasurableSet.iUnion (fun s => X.measurable_signed x (m-1) s.val)

theorem short_mass (x : ι → ZMod 2) (ℓ : ℕ) :
    X.μ.real (X.shortEvent x ℓ) = ∑ s : Short ℓ m, X.q x s.val := by
  apply measureReal_iUnion_fintype
  · intro s t hne
    exact X.signed_disjoint _ _ (fun he => hne (Subtype.ext he))
  · exact fun s => X.measurable_signed x (m-1) s.val
  · exact fun _ => measure_ne_top _ _

def pairs (ℓ : ℕ) : Pairs ι (Short ℓ m) where
  mass x s := X.q x s.val
  nonneg x s := X.q_nonneg x s.val
  subprob x := by
    rw [← X.short_mass]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  dummy := markerOnly ℓ m

def retained (ℓ : ℕ) : EventLaw ι (Short ℓ m) :=
  (X.pairs ℓ).joint (threshold (countBound ℓ m))

theorem retained_nonneg (ℓ : ℕ) (u : (ι → ZMod 2) × Short ℓ m) (b : Bool) :
    0 ≤ X.retained ℓ u b := (X.pairs ℓ).joint_nonneg _ u b

theorem retained_uniform (ℓ : ℕ) (x : ι → ZMod 2) :
    (∑ s, ∑ b, X.retained ℓ (x,s) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ) :=
  (X.pairs ℓ).joint_uniform _ x

theorem retained_threshold (ℓ : ℕ) (u : (ι → ZMod 2) × Short ℓ m)
    (hu : 0 < retainedLaw (X.retained ℓ) u) :
    threshold (countBound ℓ m) ≤ X.q u.1 u.2.val :=
  (X.pairs ℓ).threshold_on_support _ u hu

namespace Ledger
variable {X} (C : X.Ledger) {w γ K δ : ℝ}

theorem short_mass_lower (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hrisk : X.Reliable δ) (hm : 0 < m) (ℓ : ℕ) (x : ι → ZMod 2) :
    1 - δ - (K/γ) / ((ℓ:ℝ)+1) ≤ ∑ s : Short ℓ m, X.q x s.val := by
  rw [← X.short_mass]
  apply C.paid_cutoff hw hg hK hrisk x ℓ _ (X.short_measurable x ℓ)
  filter_upwards [C.successful_short x hm ℓ] with z hz
  intro he hl
  obtain ⟨s,hs,h⟩ := hz he hl
  exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,h⟩

theorem appendix_B21 (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hm : 0 < m) (hk : 1/16 < K/γ) :
    1 - 1/17 - 1/16 - 1/32 ≤ eventMass (X.retained (cutoff (K/γ))) ∧
    1/2 < eventMass (X.retained (cutoff (K/γ))) := by
  let ℓ := cutoff (K/γ)
  let η := threshold (countBound ℓ m)
  have hη : 0 < η := threshold_pos (bound_pos ℓ m)
  suffices h : 1 - 1/17 - 1/16 - 1/32 ≤ eventMass (X.retained ℓ) from
    ⟨h,lt_of_lt_of_le (by norm_num) h⟩
  apply (X.pairs ℓ).event_lower η
  intro x
  apply le_trans _ ((X.pairs ℓ).total_lower η hη.le x)
  have hl : (Fintype.card (Short ℓ m) : ℝ) * η ≤ 1/32 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (short_card ℓ m)) hη.le).trans_eq
      (threshold_eq (bound_pos ℓ m))
  apply sub_le_sub _ hl
  have hshort := C.short_mass_lower hw hg hK hrisk hm ℓ x
  apply le_trans _ hshort
  exact sub_le_sub (sub_le_sub_left (small_risk hd hL) _) (paid_tail hk)

end Ledger
end Experiment
end

section
namespace Experiment
open MeasureTheory Filter Transcript.Protocol SignatureCounting Interactive RetainedAccounting
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ I A E m)

def atom (ℓ : ℕ) (x : ι → ZMod 2) (s : Short ℓ m) : Set (Sample A E I) :=
  if threshold (countBound ℓ m) ≤ X.q x s.val then X.signed x (m-1) s.val else ∅

def kept (ℓ : ℕ) (x : ι → ZMod 2) : Set (Sample A E I) := ⋃ s, X.atom ℓ x s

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
end Experiment
end

section
namespace Experiment
open MeasureTheory SignatureCounting Interactive RetainedAccounting FiniteConditioning
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ I A E m)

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
end Experiment
end

section
open MeasureTheory SignatureCounting Interactive RetainedAccounting
namespace Experiment.Ledger
variable [MeasurableSpace A] [MeasurableSpace E] {X : Experiment ι ρ I A E m} (C : X.Ledger)
  {w γ K δ : ℝ}

/-- B.20–B.33, with the numerical cutoff, likelihood and posterior bound
derived from the same actual budget and residual smallness. -/
theorem low_fee_contradiction (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hm : 0 < m)
    (hmΦ : (m:ℝ) ≤ workflowPhi X.M X.stage)
    (hhalf : workflowPhi X.M X.stage/2 < Real.log (1/δ))
    (hk : 1/16 < K/γ) (hlo : K/γ < workflowPhi X.M X.stage/16384) : False := by
  let ℓ := cutoff (K/γ)
  let M := countBound ℓ m
  let g := eventMass (X.retained ℓ)
  have hL0 : 0 < Real.log (1/δ) := (Real.log_pos (by norm_num)).trans_le hL
  have hK0 : 0 ≤ K := by
    have h : 0 < K/γ := by linarith
    exact ((div_pos_iff_of_pos_right hg).mp h).le
  have hg' : 1/2 < g := (C.appendix_B21 hw hg hK hd hL hrisk hm hk).2
  have hg0 : 0 < g := by linarith
  obtain ⟨hΦ,he⟩ := appendix_B25 hk hlo
  have hM : Real.log M < workflowPhi X.M X.stage / 50 :=
    appendix_B26 (cutoff_bounds hk).1 he hmΦ hΦ
  obtain ⟨ha,hb,hc,hd'⟩ := appendix_B27 hM hΦ hhalf
  have hheight := (appendix_B28 (bound_pos ℓ m) hd (ha.trans (hb.trans (hc.trans hd')))).2
  have ht := positive_height hL0 hheight.le
  have hf (x) := C.prefix_integrable hw hg.le hK x (m-1) le_rfl
  exact Interactive.appendix_B33 hΦ hk hlo hM hg'
    (retained_scaled hw hg hK0 hprice hg' ht hheight.le (C.appendix_B29 hw hg hK ℓ))
    (X.appendix_B32 hd hrisk hf ℓ ht hg0)

/-- B.18, with the explicit universal constant 2⁻¹⁴. -/
theorem appendix_B3 (hr : ∀ j, 1 ≤ stageWidth X.stage j) (hR : 16 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (hd : 0 < δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ))
    (hΦ : workflowPhi X.M X.stage ≤ Real.log (1/δ) + 2 * workflowTker X.M X.stage) :
    γ * workflowPhi X.M X.stage / 2^14 ≤ K := by
  have hm := (D2.block_count_bounds X.stage hr (by omega)).1
  have h17 := log_seventeen_le hR hL
  obtain ⟨i,hi⟩ := first_index X.stage hr hm
  obtain ⟨hk1,hk2⟩ := C.appendix_B19 hw hg hK hd h17 hrisk hprice i hi
  have hk := hk2.trans_le hk1
  by_cases ht : workflowPhi X.M X.stage / 4 ≤ workflowTker X.M X.stage
  · have hb := (C.appendix_B1 hR hw hg hK hd hL hrisk).2 hprice
    have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
    have h0 := workflowTker_nonneg X.M X.stage
    apply le_trans _ hb
    have hpre : γ * workflowPhi X.M X.stage / 2^14 ≤ γ * workflowTker X.M X.stage / 4096 := by
      linarith only [mul_le_mul_of_nonneg_left ht hg.le]
    exact hpre.trans (div_le_div_of_nonneg_left (mul_nonneg hg.le h0)
      (by positivity) (by linarith [BSC.log_seven_lt_two]))
  · by_contra! h
    have hlo : K/γ < workflowPhi X.M X.stage / 16384 := by
      rw [div_lt_iff₀ hg]
      linarith
    exact C.low_fee_contradiction hw hg hK hd h17 hrisk hprice hm
      (blocks_le_phi X.M X.stage hr) (by linarith) hk hlo

end Experiment.Ledger
end

end
end PaperMath.Sensors
