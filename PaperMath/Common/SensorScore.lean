module

public import PaperMath.Common.SensorGroups

/-! B.6 for local tests. The score counts one observation per test, and the partition uses its stage. The alphabet of answers still consists of the actual coordinate blocks. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}

open Observation.Experiment (stageCost stageCost_nonneg score rawWord score_bounds score_abs score_zero score_cases average_sums)

section
open Transcript.Protocol TranscriptEntropy
namespace Experiment
variable [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)

theorem tally_partition (o : List (I × Bool)) :
    (∑ j, tally (X.blockMask j) o) = o.length := by
  induction o using List.reverseRecOn with
  | nil => simp [tally]
  | append_singleton o p ih =>
    obtain ⟨i,b⟩ := p
    simp only [tally_snoc,Finset.sum_add_distrib,ih,List.length_append,List.length_singleton]
    simp [blockMask, ← Fin.ext_iff]
end Experiment
end

section
namespace Experiment
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)

abbrev tr (k : ℕ) (z : Sample A E I) (x : ι → ZMod 2) (j : ℕ) :=
  X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) j k z.2 (X.data x)

def factor (k : ℕ) (z : Sample A E I) (x : ι → ZMod 2) (j : Fin m) : ℝ :=
  Transcript.Protocol.retained (X.blockMask j) (X.test z.1.2 j x)
    (X.answer x j.val) (X.tr k z x j.val)

theorem factor_bounds (k : ℕ) (z : Sample A E I) (x : ι → ZMod 2) (j : Fin m) :
    0 ≤ X.factor k z x j ∧ X.factor k z x j ≤ 1 := retained_bounds _ _ _ _

def accurate (k : ℕ) (z : Sample A E I) (T : (ι → ZMod 2) → List Bool)
    (j : Fin m) (x : ι → ZMod 2) : Prop :=
  ∃ H o, X.tr k z x j.val = some (.chosen (X.answer x j.val) H o) ∧
    paidWord H <+: T x ∧ opening j.val H ∧
    ¬ X.minority z.1.2 j (X.earlier j x) H (X.answer x j.val)

theorem accurate_unique (k : ℕ) (z : Sample A E I) (T : (ι → ZMod 2) → List Bool)
    (j : Fin m) (x y : ι → ZMod 2) (ht : T x = T y)
    (he : ∀ i, (X.stage i).val < j.val → x i = y i)
    (hx : X.accurate k z T j x) (hy : X.accurate k z T j y) :
    currentRestriction X.stage j.val x = currentRestriction X.stage j.val y := by
  obtain ⟨L,u,hl,pl,hL,mL⟩ := hx
  obtain ⟨K,v,hk,pk,hK,mK⟩ := hy
  rw [ht] at pl
  have hw := X.common_free_history z.1.1 z.1.2 j x y he L K u v (T y)
    hL hK pl pk k [] [] (by simp [completed]) z.2 hl hk
  subst K
  have hv : X.earlier j x = X.earlier j y := by
    funext i
    unfold earlier
    split_ifs with hi
    · exact he i hi
    · rfl
  rw [← hv] at mK
  have h := unique_majority (X.peers z.1.2 j (X.earlier j x) L)
    (fun b => X.answer b j.val) (X.answer x j.val) (X.answer y j.val) mL mK
  funext i
  exact (blockAnswer_eq_iff X.stage X.u x y j.val).mp h i.val i.property

theorem miss_le_one {α : Type*} (D : α → Prop) (v : α) : miss D v ≤ 1 := by
  unfold miss
  split_ifs <;> norm_num

theorem stage_miss (k : ℕ) (z : Sample A E I) (T : (ι → ZMod 2) → List Bool)
    (x : ι → ZMod 2) (H : Public ι) (o : List (I × Bool))
    (he : X.tr k z x (m-1) = some (.chosen (X.answer x (m-1)) H o))
    (ht : T x = paidWord H) {L : ℝ} (hL : 0 < L) (j : Fin m) :
    miss (X.accurate k z T j) x ≤ bitStage H j +
      (4/L) * (tally (X.blockMask j) o:ℝ) + Real.exp (L/2) * X.factor k z x j := by
  have hn := (X.factor_bounds k z x j).1
  by_cases hb : j.val ∈ paidStages 0 H
  · rw [bitStage,ite_eq_left hb]
    exact (miss_le_one _ _).trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  rw [bitStage,ite_eq_right hb,zero_add]
  obtain ⟨K,v,hd,_,_,hk,htally⟩ := X.P.project_signed_trace z.1.1 (X.M.mulVec x)
    z.1.2 (X.answer x) (m-1) j.val (by omega) (X.blockMask j) (X.blockMask_ends j)
    k z.2 (X.data x) H o he
  have hp := X.P.chosen_history_prefix _ _ _ _ _ _ _ _ _ _ _ he K hd
  have ho := opening_of_free K j.val (X.P.chosen_completed _ _ _ _ _ _ _ _ _ _ hk)
    (fun h => hb (paidStages_subset hp h))
  by_cases hmin : X.minority z.1.2 j (X.earlier j x) K (X.answer x j.val)
  · have hm : X.test z.1.2 j x K := ⟨ho,hmin⟩
    have hh : X.tr k z x j.val = some (.chosen (X.answer x j.val) K v) := hk
    rw [factor,hh,Transcript.Protocol.retained,ite_eq_left ⟨rfl,hm⟩,htally]
    exact (miss_le_one _ _).trans (observation_cost hL _)
  · have ha : X.accurate k z T j x := ⟨K,v,hk,ht.symm ▸ paid_prefix hp,ho,hmin⟩
    rw [miss,ite_eq_left ha]
    positivity

theorem total_misses (k : ℕ) (z : Sample A E I) (T : (ι → ZMod 2) → List Bool)
    (x : ι → ZMod 2) (H : Public ι) (o : List (I × Bool))
    (he : X.tr k z x (m-1) = some (.chosen (X.answer x (m-1)) H o))
    (ht : T x = paidWord H) {L : ℝ} (hL : 0 < L) :
    ∑ j, miss (X.accurate k z T j) x ≤ (paidLength H:ℝ) +
      (4/L) * o.length + Real.exp (L/2) * ∑ j, X.factor k z x j := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => X.stage_miss k z T x H o he ht hL j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Nat.cast_sum,X.tally_partition] at h
  exact h.trans (add_le_add (add_le_add (bitStage_sum H) le_rfl) le_rfl)
end Experiment
end

section
namespace Experiment
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)


abbrev token (L R : ℝ) (k : ℕ) (z : Sample A E I) (x : ι → ZMod 2) : List Bool :=
  rawWord L R (X.answer x (m-1)) (X.tr k z x (m-1))

abbrev credit (L R : ℝ) (k : ℕ) (z : Sample A E I) (x : ι → ZMod 2) : ℝ :=
  score L R (X.answer x (m-1)) (X.tr k z x (m-1))

theorem pathwise_charge {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hm : (m:ℝ) ≤ R)
    (k : ℕ) (z : Sample A E I) (x : ι → ZMod 2) :
    2 * ((X.token L R k z x).length:ℝ) +
      10 * (∑ j, miss (X.accurate k z (X.token L R k z) j) x) +
      10 * R * X.credit L R k z x ≤
      10 * R + 10 * Real.exp (L/2) * ∑ j, X.factor k z x j := by
  rcases score_cases L R (X.answer x (m-1)) (X.tr k z x (m-1)) with
    ⟨hs,ht⟩ | ⟨H,o,he,ht,hs⟩
  · have hu : ∑ j, miss (X.accurate k z (X.token L R k z) j) x ≤ (m:ℝ) := by
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => miss_le_one (X.accurate k z (X.token L R k z) j) x))
    have hn : 0 ≤ ∑ j, X.factor k z x j :=
      Finset.sum_nonneg fun j _ => (X.factor_bounds k z x j).1
    change X.credit L R k z x = 0 at hs
    change X.token L R k z x = [] at ht
    rw [hs,ht,List.length_nil,Nat.cast_zero]
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith
  · change X.token L R k z x = paidWord H at ht
    change X.credit L R k z x = _ at hs
    have h := X.total_misses k z (X.token L R k z) x H o he ht hL
    have heq : 10 * R * X.credit L R k z x = 10 * R - 10 * stageCost L H o := by
      rw [hs]
      field_simp
    rw [heq,ht,paid_length]
    unfold stageCost
    linarith [Nat.cast_nonneg (paidLength H) (α := ℝ)]

theorem slice_bound {L : ℝ} (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hm : (m:ℝ) ≤ Fintype.card ι) (hw : ∀ j, stageWidth X.stage j ≤ 4)
    (k : ℕ) (z : Sample A E I) :
    10 * (Fintype.card ι:ℝ) * (∑ x, X.credit L (Fintype.card ι) k z x) -
      10 * Real.exp (L/2) * (∑ j, ∑ x, X.factor k z x j) ≤
      (1 + (m:ℝ)/32 + 9 * Fintype.card ι) * Fintype.card (ι → ZMod 2) := by
  let T := X.token L (Fintype.card ι) k z
  have hh := uniform_hit_bound X.stage hw T (X.accurate k z T) (X.accurate_unique k z T)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => X.pathwise_charge hL hr hm k z x)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hs
  rw [Finset.sum_comm (f := fun j x => X.factor k z x j)]
  unfold T at hh
  linarith only [hh,hs]
end Experiment
end

section
namespace Experiment
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)

abbrev noise :=
  TranscriptNoise.streamLaw (TranscriptNoise.vectorWeight X.p)
    (TranscriptNoise.vectorWeight_nonneg X.nonnegative X.le_one)
    (TranscriptNoise.vectorWeight_sum X.p)

theorem noise_trace (ae : A × E) (x : ι → ZMod 2) (k j : ℕ)
    (f : Option (PrefixTrace I (BlockAnswer ι)) → ℝ) (hb : ∀ v, |f v| ≤ 1) :
    Integrable (fun w => f (X.tr k (ae,w) x j)) X.noise ∧
      (∫ w, f (X.tr k (ae,w) x j) ∂X.noise) =
        (X.P.actualTrace ae.1 (X.M.mulVec x) ae.2 (X.answer x) j k [] []).mean
          X.p (X.data x) f := by
  constructor
  · apply (integrable_const (1:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      intro S _
      exact X.P.measurable_actualTrace_test (Ω := ℕ → I → Bool) X.measurable
        (fun _ => ae.1) (fun _ => ae.2) measurable_const measurable_const
        (X.M.mulVec x) (X.answer x) j (X.data x) (fun v => f v ∈ S) k [] [] id measurable_id
    · exact Eventually.of_forall fun w => by
        simpa only [Real.norm_eq_abs] using hb (X.tr k (ae,w) x j)
  · simpa only [QueryTree.realizeStream_eq_evaluate,QueryTree.mean,tr,Rules.finiteTrace,noise] using
      QueryTree.realizeStream_integral X.nonnegative X.le_one (X.data x)
        (X.P.actualTrace ae.1 (X.M.mulVec x) ae.2 (X.answer x) j k [] []) f

abbrev meanCredit (L : ℝ) (k : ℕ) (x : ι → ZMod 2) (ae : A × E) : ℝ :=
  (X.P.actualTrace ae.1 (X.M.mulVec x) ae.2 (X.answer x) (m-1) k [] []).mean
    X.p (X.data x) (score L (Fintype.card ι) (X.answer x (m-1)))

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
end Experiment
end

section
namespace Experiment
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)

open scoped Topology

abbrev finalCredit (L : ℝ) (x : ι → ZMod 2) (z : Sample A E I) : ℝ :=
  score L (Fintype.card ι) (X.answer x (m-1))
    (X.P.successTrace (X.M.mulVec x) (X.answer x) (m-1) (X.data x) z)

theorem credit_integrable {L : ℝ} (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (x : ι → ZMod 2) : Integrable (X.finalCredit L x) X.μ := by
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    intro S _
    exact X.P.measurable_successTrace_test X.measurable (X.M.mulVec x) (X.answer x)
      (m-1) (X.data x) (fun v => score L (Fintype.card ι) (X.answer x (m-1)) v ∈ S)
  · apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    exact score_abs hL hr _ _

theorem finite_bound {L δ : ℝ} (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hm : (m:ℝ) ≤ Fintype.card ι) (hw : ∀ j, stageWidth X.stage j ≤ 4)
    (hrisk : X.Reliable δ) (k : ℕ) :
    10 * (Fintype.card ι:ℝ) * (∑ x, ∫ z, X.credit L (Fintype.card ι) k z x ∂X.μ) -
      20 * Real.exp (L/2) * ((m:ℝ) * (Fintype.card (ι → ZMod 2) * δ)) ≤
      (1 + (m:ℝ)/32 + 9 * Fintype.card ι) * Fintype.card (ι → ZMod 2) := by
  let μ := X.privateA.prod X.privateE
  have hf (x) := X.P.trace_expectation X.privateA X.privateE X.nonnegative X.le_one
    X.measurable (X.M.mulVec x) (X.answer x) (m-1) k (X.data x)
    (score L (Fintype.card ι) (X.answer x (m-1))) (score_abs hL hr _)
  have hg (j : Fin m) (x) := X.P.loss_expectation X.privateA X.privateE X.nonnegative X.le_one
    X.measurable (X.M.mulVec x) (X.answer x) j.val k (X.data x)
  have h := average_sums μ (X.meanCredit L k) (X.errorAt k)
    (fun x => (hf x).1) (fun j x => (hg j x).1) _ _ _ (X.noise_bound hL hr hm hw k)
  have he (x) : (∫ ae, X.meanCredit L k x ae ∂μ) =
      ∫ z, X.credit L (Fintype.card ι) k z x ∂X.μ := (hf x).2
  simp only [he] at h
  have hi (j : Fin m) (x) : (∫ ae, X.errorAt k j x ae ∂μ) ≤ δ :=
    le_trans (X.P.risk_prefix_bound X.privateA X.privateE X.nonnegative X.le_one
      X.measurable (X.M.mulVec x) (X.answer x) (m-1) j.val (by omega) k (X.data x)) (hrisk x)
  have hu := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun x _ => hi j x
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hu (by positivity))) h

theorem limit_bound {L δ : ℝ} (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hm : (m:ℝ) ≤ Fintype.card ι) (hw : ∀ j, stageWidth X.stage j ≤ 4)
    (hrisk : X.Reliable δ) :
    10 * (Fintype.card ι:ℝ) * (∑ x, ∫ z, X.finalCredit L x z ∂X.μ) -
      20 * Real.exp (L/2) * ((m:ℝ) * (Fintype.card (ι → ZMod 2) * δ)) ≤
      (1 + (m:ℝ)/32 + 9 * Fintype.card ι) * Fintype.card (ι → ZMod 2) := by
  have ht (x) : Tendsto (fun k => ∫ z, X.credit L (Fintype.card ι) k z x ∂X.μ)
      atTop (𝓝 (∫ z, X.finalCredit L x z ∂X.μ)) :=
    X.P.success_integral_limit X.measurable X.μ (X.M.mulVec x) (X.answer x)
      (m-1) (X.data x) _ (score_zero _ _ _) (score_abs hL hr _)
  have hsum := tendsto_finsetSum Finset.univ (fun x _ => ht x)
  exact le_of_tendsto ((hsum.const_mul (10 * (Fintype.card ι:ℝ))).sub_const _)
    (Eventually.of_forall (X.finite_bound hL hr hm hw hrisk))
end Experiment
end

end
end PaperMath.Sensors
