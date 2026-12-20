module

public import PaperMath.Appendix.A1Matrix

/-!
# The lifted values and past offsets in equation (A.3)

Source: final PDF, physical page 18, the unnumbered paragraph after Lemma A.1.
For one lifted row `[P_j,Q_j,0]`, `pastContribution` is its row of `P_j x_{<j}`,
and the current restricted dot product is its row of `Q_j x_{B_j}`.
The theorem applies to every lifted row supplied by A.1; its record decoder is
proved to exist from membership in the actual row space of A.
As elsewhere in this project, block indices start at zero.
-/

@[expose] public section

namespace PaperMath

variable {K ι ρ : Type*} [Field K] [Fintype ι] {m : ℕ}

/-- Every row-space value is a linear function of the expert's actual record. -/
theorem exists_recordDecoder (A : Matrix ρ ι K) {v : ι → K} (hv : v ∈ rowSpace A) :
    ∃ decoder : (ρ → K) →ₗ[K] K, ∀ x : ι → K,
      decoder (A.mulVec x) = dotProduct v x := by
  change v ∈ Submodule.span K (Set.range A.row) at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact ⟨LinearMap.proj i, fun x => rfl⟩
  | zero =>
    exact ⟨0, fun x => by simp⟩
  | add a b ha hb iha ihb =>
    obtain ⟨da, hda⟩ := iha
    obtain ⟨db, hdb⟩ := ihb
    refine ⟨da + db, ?_⟩
    intro x
    simp only [LinearMap.add_apply, hda, hdb, add_dotProduct]
  | smul c a ha ih =>
    obtain ⟨da, hda⟩ := ih
    refine ⟨c • da, ?_⟩
    intro x
    simp only [LinearMap.smul_apply, hda, smul_dotProduct]

/-- Two states with the same expert record agree on every row-space value. -/
theorem rowSpace_value_eq_of_record_eq (A : Matrix ρ ι K) {v x y : ι → K}
    (hv : v ∈ rowSpace A) (hrecord : A.mulVec x = A.mulVec y) :
    dotProduct v x = dotProduct v y := by
  obtain ⟨decoder, hdecoder⟩ := exists_recordDecoder A hv
  rw [← hdecoder x, ← hdecoder y, hrecord]

/-- The contribution of coordinates in blocks strictly preceding the current block. -/
def pastContribution (stage : ι → Fin m) (j : ℕ) (v x : ι → K) : K :=
  ∑ i, if (stage i).val < j then v i * x i else 0

/-- A supported lifted row splits into its past and current contributions. -/
theorem lifted_value_split (stage : ι → Fin m) (j : ℕ) {v : ι → K}
    (hv : v ∈ prefixSupport stage (j + 1)) (x : ι → K) :
    dotProduct v x = pastContribution stage j v x +
      dotProduct (currentRestriction stage j v) (currentRestriction stage j x) := by
  classical
  have hcurrent : (∑ i, if (stage i).val = j then v i * x i else 0) =
      dotProduct (currentRestriction stage j v) (currentRestriction stage j x) := by
    rw [← currentExtension_dot]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : (stage i).val = j
    · simp [currentExtension, currentRestriction, h]
    · simp [currentExtension, h]
  rw [← hcurrent]
  unfold pastContribution dotProduct
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hpast : (stage i).val < j
  · have hcurrent : (stage i).val ≠ j := Nat.ne_of_lt hpast
    simp [hpast, hcurrent]
  · by_cases hcurrent : (stage i).val = j
    · simp [hcurrent]
    · have hfuture : j + 1 ≤ (stage i).val := by omega
      simp [hpast, hcurrent, hv i hfuture]

/-- Knowing the correct earlier coordinates fixes the entire past offset. -/
theorem pastContribution_eq_of_prefix_eq (stage : ι → Fin m) (j : ℕ)
    (v x y : ι → K) (hprefix : ∀ i, (stage i).val < j → y i = x i) :
    pastContribution stage j v y = pastContribution stage j v x := by
  unfold pastContribution
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs with h
  · rw [hprefix i h]
  · rfl

/-- The complete mathematical content of the unnumbered paragraph containing (A.3):
the lifted value is already determined by the expert record, decomposes as stated,
and subtraction of an offset computed from a correct prefix recovers the current value. -/
theorem appendix_A_offset (A : Matrix ρ ι K) (stage : ι → Fin m) (j : ℕ)
    {v : ι → K} (hv : v ∈ prefixKnowledge (rowSpace A) stage (j + 1)) :
    ∃ decoder : (ρ → K) →ₗ[K] K,
      (∀ x : ι → K, decoder (A.mulVec x) = dotProduct v x) ∧
      (∀ x : ι → K, decoder (A.mulVec x) = pastContribution stage j v x +
        dotProduct (currentRestriction stage j v) (currentRestriction stage j x)) ∧
      (∀ x y : ι → K, (∀ i, (stage i).val < j → y i = x i) →
        decoder (A.mulVec x) - pastContribution stage j v y =
          dotProduct (currentRestriction stage j v) (currentRestriction stage j x)) := by
  obtain ⟨decoder, hdecoder⟩ := exists_recordDecoder A hv.1
  refine ⟨decoder, hdecoder, ?_, ?_⟩
  · intro x
    rw [hdecoder x]
    exact lifted_value_split stage j hv.2 x
  · intro x y hprefix
    rw [hdecoder x, lifted_value_split stage j hv.2 x,
      pastContribution_eq_of_prefix_eq stage j v x y hprefix]
    exact add_sub_cancel_left _ _

end PaperMath
