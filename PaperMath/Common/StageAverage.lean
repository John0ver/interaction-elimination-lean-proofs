module

public import PaperMath.Common.StageScore

/-! Integration in two steps. For a fixed pair of private tapes the
minority test is a fixed history predicate. After noise integration only
the usual score and failure probabilities need be integrated over tapes. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

theorem average_sums {Ω α J : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : α → Ω → ℝ) (G : J → α → Ω → ℝ)
    (hf : ∀ x, Integrable (F x) μ) (hg : ∀ j x, Integrable (G j x) μ)
    (c d b : ℝ) (h : ∀ z, c * (∑ x, F x z) - d * (∑ j, ∑ x, G j x z) ≤ b) :
    c * (∑ x, ∫ z, F x z ∂μ) - d * (∑ j, ∑ x, ∫ z, G j x z ∂μ) ≤ b := by
  have hf' := integrable_finsetSum Finset.univ (fun x _ => hf x)
  have hg' (j) := integrable_finsetSum Finset.univ (fun x _ => hg j x)
  have hgg := integrable_finsetSum Finset.univ (fun j _ => hg' j)
  have hi := integral_mono ((hf'.const_mul c).sub (hgg.const_mul d)) (integrable_const b) h
  change (∫ z, c * (∑ x, F x z) - d * (∑ j, ∑ x, G j x z) ∂μ) ≤ ∫ _z, b ∂μ at hi
  rw [integral_sub (hf'.const_mul c) (hgg.const_mul d),integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun x _ => hf x),integral_finsetSum _ (fun j _ => hg' j)] at hi
  have he (j) : (∫ z, ∑ x, G j x z ∂μ) = ∑ x, ∫ z, G j x z ∂μ :=
    integral_finsetSum _ (fun x _ => hg j x)
  simpa only [integral_const,probReal_univ,one_smul,he] using hi

abbrev noise :=
  TranscriptNoise.streamLaw (TranscriptNoise.vectorWeight X.p)
    (TranscriptNoise.vectorWeight_nonneg X.nonnegative X.le_one)
    (TranscriptNoise.vectorWeight_sum X.p)

theorem noise_trace (ae : A × E) (x : ι → ZMod 2) (k j : ℕ)
    (f : Option (PrefixTrace ι (BlockAnswer ι)) → ℝ) (hb : ∀ v, |f v| ≤ 1) :
    Integrable (fun w => f (X.tr k (ae,w) x j)) X.noise ∧
      (∫ w, f (X.tr k (ae,w) x j) ∂X.noise) =
        (X.P.actualTrace ae.1 (X.M.mulVec x) ae.2 (X.answer x) j k [] []).mean
          X.p (observedBits x) f := by
  constructor
  · apply (integrable_const (1:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      intro S _
      exact X.P.measurable_actualTrace_test (Ω := ℕ → ι → Bool) X.measurable
        (fun _ => ae.1) (fun _ => ae.2) measurable_const measurable_const
        (X.M.mulVec x) (X.answer x) j (observedBits x) (fun v => f v ∈ S) k [] [] id measurable_id
    · exact Eventually.of_forall fun w => by
        simpa only [Real.norm_eq_abs] using hb (X.tr k (ae,w) x j)
  · simpa only [QueryTree.realizeStream_eq_evaluate,QueryTree.mean,tr,Rules.finiteTrace,noise] using
      QueryTree.realizeStream_integral X.nonnegative X.le_one (observedBits x)
        (X.P.actualTrace ae.1 (X.M.mulVec x) ae.2 (X.answer x) j k [] []) f

abbrev meanCredit (L : ℝ) (k : ℕ) (x : ι → ZMod 2) (ae : A × E) : ℝ :=
  (X.P.actualTrace ae.1 (X.M.mulVec x) ae.2 (X.answer x) (m-1) k [] []).mean
    X.p (observedBits x) (score L (Fintype.card ι) (X.answer x (m-1)))

abbrev errorAt (k : ℕ) (j : Fin m) (x : ι → ZMod 2) (ae : A × E) : ℝ :=
  X.prefixError ae.1 ae.2 j k [] [] x

theorem noise_bound {L : ℝ} (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hm : (m:ℝ) ≤ Fintype.card ι) (hw : ∀ j, stageWidth X.stage j ≤ 4)
    (k : ℕ) (ae : A × E) :
    10 * (Fintype.card ι:ℝ) * (∑ x, X.meanCredit L k x ae) -
      20 * Real.exp (L/2) * (∑ j, ∑ x, X.errorAt k j x ae) ≤
      (1 + (m:ℝ)/32 + 9 * Fintype.card ι) * Fintype.card (ι → ZMod 2) := by
  have hf (x) := X.noise_trace ae x k (m-1)
    (score L (Fintype.card ι) (X.answer x (m-1))) (score_abs hL hr _)
  have hg (j : Fin m) (x) := X.noise_trace ae x k j.val
    (Transcript.Protocol.retained (X.blockMask j) (X.test ae.2 j x) (X.answer x j.val))
    (fun v => by
      rw [abs_of_nonneg (retained_bounds _ _ _ _).1]
      exact (retained_bounds _ _ _ _).2)
  have he (x) : (∫ w, X.credit L (Fintype.card ι) k (ae,w) x ∂X.noise) =
      X.meanCredit L k x ae := (hf x).2
  have he' (j x) : (∫ w, X.factor k (ae,w) x j ∂X.noise) =
      X.weightedFree ae.1 ae.2 j k [] [] x := (hg j x).2
  have h := average_sums X.noise (fun x w => X.credit L (Fintype.card ι) k (ae,w) x)
    (fun j x w => X.factor k (ae,w) x j) (fun x => (hf x).1) (fun j x => (hg j x).1)
    _ _ _ (fun w => X.slice_bound hL hr hm hw k (ae,w))
  simp only [he,he'] at h
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun j _ => X.fixed_tape_comparison ae.1 ae.2 j k)
  rw [← Finset.mul_sum] at hc
  unfold errorAt
  linarith only [h,mul_le_mul_of_nonneg_left hc (Real.exp_pos (L/2)).le]

end
end PaperMath.Observation.Experiment
