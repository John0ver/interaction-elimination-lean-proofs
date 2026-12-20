module

public import PaperMath.Common.GraphVote
public import PaperMath.Common.GraphTuning

/-! L.27–L.28. Exact independence, the full additive error law and the upper tail at the rounded radius. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open BSC
variable {p : Fin r → ℝ} {δ : ℝ} {s : ℕ}

theorem error_independent (p : Fin r → ℝ) (s : ℕ) (S : Edges r) :
    prob (flips p s) (fun w => S ⊆ supp (errorWord w)) = ∏ i ∈ S, errorRate p s i := by
  let A : Fin r → (Fin s → Bool) → Prop := fun i w => i ∈ S → majorityBit w = true
  have he : (fun w : Tape r s => S ⊆ supp (errorWord w)) =
      (fun w => ∀ i, A i (w i)) := by
    funext w
    exact propext ⟨fun h i hi => (error_mem w i).mp (h hi),
      fun h i hi => (error_mem w i).mpr (h i hi)⟩
  rw [he,flips,prob_prod]
  have h (i : Fin r) :
      prob (coordinateTapeLaw p s i) (A i) = if i ∈ S then errorRate p s i else 1 := by
    by_cases hi : i ∈ S
    · simp [A,hi,errorRate]
    · simp [A,hi,prob,flag,coordinateTapeLaw_sum]
  simp only [h,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem error_distribution (p : Fin r → ℝ) (s : ℕ) (e : Bits r) :
    prob (flips p s) (fun w => errorWord w = e) =
      ∏ i, if e i = 0 then 1-errorRate p s i else errorRate p s i := by
  let A : Fin r → (Fin s → Bool) → Prop :=
    fun i w => LocalParity.bit (majorityBit w) = e i
  have he : (fun w : Tape r s => errorWord w = e) =
      (fun w => ∀ i, A i (w i)) := by
    funext w
    exact propext funext_iff
  rw [he,flips,prob_prod]
  apply Finset.prod_congr rfl
  intro i _
  rcases ResidualChecks.binaryScalar_cases (e i) with h|h
  · rw [h]
    simp only [↓reduceIte,errorRate,← prob_not (coordinateTapeLaw_sum p s i)]
    congr 1
    funext w
    simp [A,h,LocalParity.bit]
  · simp [A,h,LocalParity.bit,errorRate]

theorem error_expectation (p : Fin r → ℝ) (s : ℕ) :
    (∑ w, flips p s w * (wt (errorWord w):ℝ)) = ∑ i, errorRate p s i := by
  have he (w : Tape r s) :
      (wt (errorWord w):ℝ) = ∑ i, flag (({i} : Edges r) ⊆ supp (errorWord w)) := by
    simp only [wt,flag,Finset.singleton_subset_iff,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact (error_independent p s {i}).trans (Finset.prod_singleton _ _)

theorem Noise.error_le (h : Noise p) (δ : ℝ) (i : Fin r) :
    errorRate p (samples δ) i ≤ qbar δ :=
  (h.rate_le (samples_pos _) i).trans (samples_error _)

theorem Noise.markov (h : Noise p) (hr : 1 ≤ r) (δ : ℝ) :
    prob (flips p (samples δ)) (fun w => radius r δ < wt (errorWord w)) ≤
      (r:ℝ)*qbar δ/radius r δ ∧ (r:ℝ)*qbar δ/radius r δ ≤ 1/8 := by
  have ht : (0:ℝ) < radius r δ := Nat.cast_pos.mpr (radius_pos hr δ)
  constructor
  · have hm := prob_markov (h.flips_nonneg (samples δ))
      (fun w => (wt (errorWord w):ℝ)) (fun _ => Nat.cast_nonneg _) ht
    simp only [Nat.cast_lt,error_expectation] at hm
    apply hm.trans
    apply div_le_div_of_nonneg_right _ ht.le
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.error_le δ i))
  · rw [div_le_iff₀ ht]
    linarith only [radius_rate r δ]

end
end PaperMath.Graph
