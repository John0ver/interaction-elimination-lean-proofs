module

public import PaperMath.Common.InteractiveParameters
public import PaperMath.Common.RetainedPairs
public import PaperMath.Common.PaidCutoff

/-! Retain the actual world/signature pairs of B.20. The loss bound holds
separately in each world, so it also holds under the uniform prior. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Filter Transcript.Protocol SignatureCounting Interactive RetainedAccounting
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

abbrev Short (ℓ m : ℕ) := ↥(shortWords ℓ m)

def markerOnly (ℓ m : ℕ) : Short ℓ m :=
  ⟨List.replicate m .completion,Finset.mem_biUnion.mpr
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),by simp [words]⟩⟩

theorem short_card (ℓ m : ℕ) : Fintype.card (Short ℓ m) ≤ countBound ℓ m := by
  simpa only [Short,Fintype.card_coe] using card_shortWords ℓ m

def shortEvent (x : ι → ZMod 2) (ℓ : ℕ) : Set (Sample A E ι) :=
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
end
end PaperMath.Observation.Experiment
