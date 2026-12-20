module

public import PaperMath.Common.RecordCells
public import PaperMath.Common.InteractiveParameters

/-! B.23–B.24 and the weighted form of B.36. All means are taken
on the true signature event, using no counterfactual query charges. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter Transcript.Protocol SignatureCounting Interactive
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}

theorem height_le_sum {η δ q r : ℝ} (hη : 0 < η) (hd : 0 < δ) (hq : η ≤ q)
    (h : η * (q * Real.exp (-(Real.log 7) * r)) ≤ δ) :
    height η δ ≤ r := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  have ht : η^2 * Real.exp (-(Real.log 7) * r) ≤ δ := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le) hη.le).trans h
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm δ] at ht
  have he := Real.log_le_log (div_pos (pow_pos hη 2) hd)
    ((div_le_iff₀ hd).mpr ht)
  rw [Real.log_exp] at he
  rw [height,div_le_iff₀ h7,mul_comm]
  exact he

namespace Experiment
variable [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

/-- Conditional on full success with exactly the given signature.
The value at a zero-probability signature is unused. -/
def signedMean (x : ι → ZMod 2) (s : Word) (i : ι) : ℝ :=
  (∫ z in X.signed x (m-1) s, (X.calls x (m-1) z i : ℝ) ∂X.μ) / X.q x s

theorem signedMean_nonneg (x : ι → ZMod 2) (s : Word) (i : ι) :
    0 ≤ X.signedMean x s i :=
  div_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _)) (X.q_nonneg x s)

theorem Ledger.actual_signedMean {X : Experiment ι ρ A E m} (C : X.Ledger)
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
  simp [calls,Rules.successCalls,ht,successReads,queries,hobs]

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
  have h := (X.P.appendix_B2_matrix X.privateA X.privateE X.nonnegative X.le_one
    X.measurable X.M X.stage X.localQueries X.u j s x X.low X.high hrisk).2.2.2 y hprev hdiff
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
end PaperMath.Observation
