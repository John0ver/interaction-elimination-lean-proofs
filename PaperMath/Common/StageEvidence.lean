module

public import PaperMath.Common.StageCounting

/-! B.41–B.53, a finite realization with shared private tapes and noise.
A strict majority, when present, predicts a single block. Every miss on
a successful path consumes a paid bit, a query charge or a likelihood term. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

abbrev tr (k : ℕ) (z : Sample A E ι) (x : ι → ZMod 2) (j : ℕ) :=
  X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) j k z.2 (observedBits x)

def factor (k : ℕ) (z : Sample A E ι) (x : ι → ZMod 2) (j : Fin m) : ℝ :=
  Transcript.Protocol.retained (X.blockMask j) (X.test z.1.2 j x)
    (X.answer x j.val) (X.tr k z x j.val)

theorem factor_bounds (k : ℕ) (z : Sample A E ι) (x : ι → ZMod 2) (j : Fin m) :
    0 ≤ X.factor k z x j ∧ X.factor k z x j ≤ 1 := retained_bounds _ _ _ _

def accurate (k : ℕ) (z : Sample A E ι) (T : (ι → ZMod 2) → List Bool)
    (j : Fin m) (x : ι → ZMod 2) : Prop :=
  ∃ H o, X.tr k z x j.val = some (.chosen (X.answer x j.val) H o) ∧
    paidWord H <+: T x ∧ opening j.val H ∧
    ¬ X.minority z.1.2 j (X.earlier j x) H (X.answer x j.val)

theorem accurate_unique (k : ℕ) (z : Sample A E ι) (T : (ι → ZMod 2) → List Bool)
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

theorem stage_miss (k : ℕ) (z : Sample A E ι) (T : (ι → ZMod 2) → List Bool)
    (x : ι → ZMod 2) (H : Public ι) (o : List (ι × Bool))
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
    k z.2 (observedBits x) H o he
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

theorem total_misses (k : ℕ) (z : Sample A E ι) (T : (ι → ZMod 2) → List Bool)
    (x : ι → ZMod 2) (H : Public ι) (o : List (ι × Bool))
    (he : X.tr k z x (m-1) = some (.chosen (X.answer x (m-1)) H o))
    (ht : T x = paidWord H) {L : ℝ} (hL : 0 < L) :
    ∑ j, miss (X.accurate k z T j) x ≤ (paidLength H:ℝ) +
      (4/L) * o.length + Real.exp (L/2) * ∑ j, X.factor k z x j := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => X.stage_miss k z T x H o he ht hL j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Nat.cast_sum,X.tally_partition] at h
  exact h.trans (add_le_add (add_le_add (bitStage_sum H) le_rfl) le_rfl)

end
end PaperMath.Observation.Experiment
